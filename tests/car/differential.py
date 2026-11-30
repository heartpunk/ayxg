"""Cross-language properties for the production AYXG and CARv1 readers and writers."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import dag_cbor
from hypothesis import example, given, settings, strategies as st
import ipld_car
from multiformats import CID, multihash, varint

from ayxg import BoolSort, Declaration, QFAbvContext, QFAbvStep, QFAbvUpdate, QFAbvValuation, eval_step
from ayxg import model_schema
from ayxg.cbor_codec import decode_document, encode_document, loads
from ayxg.expr import TermSort, TypedExpr
from ayxg.qfabv import decode_sort
import car_schema
from programs import Assignment, Direct, Edge, EdgeId, Error, Gap, Occurrence, Program, Summary, Symbolic, programs
from schema_cases import examples as schema_examples
from writer_cases import check_writer_cases


def model(site, width, value):
    bv = TypedExpr.bv_lit
    op = TypedExpr.binary
    rip = TypedExpr.var("rip", TermSort.bv(64))
    value_reg = TypedExpr.var("value", TermSort.bv(width))
    pc_matches = op("eq", bv(64, site), rip)
    matches = op("eq", value_reg, bv(width, value))
    next_pc = bv(64, site + 1)
    normal = Edge(site, EdgeId(site, 0), Summary(
        op("bool_and", pc_matches, matches), Direct(site + 1), next_pc,
        (Assignment("rip", next_pc), Assignment("value", op("bv_add", value_reg, bv(width, value)))),
    ))
    fault = Edge(site, EdgeId(site, 1), Summary(
        op("bool_and", pc_matches, TypedExpr.negate(matches)), Error(), rip, (),
    ), "Ijk_SigFPE_IntDiv", "integer_division")
    declarations = (Declaration("rip", TermSort.bv(64)), Declaration("value", TermSort.bv(width)),
                    Declaration("unchanged", TermSort.bv(8)))
    return Program(declarations, (Occurrence(site), Occurrence(site + 1)), (normal, fault),
                   (Gap(site + 1, "unsupported"),))


def successors(program, valuations):
    ctx = QFAbvContext(program.declarations)
    identity = QFAbvUpdate.identity(ctx)
    slots = {decl.name: index for index, decl in enumerate(ctx.declarations)}
    steps = []
    for edge in program.local_edges:
        rhs = list(identity.rhs)
        for assignment in edge.summary.simultaneous_update:
            rhs[slots[assignment.name]] = ctx.expression(assignment.value, decode_sort(assignment.value.sort))
        steps.append(QFAbvStep(ctx.expression(edge.summary.guard, BoolSort()), QFAbvUpdate(ctx, ctx, tuple(rhs))))
    result = []
    for values in valuations:
        before = QFAbvValuation(ctx, values)
        targets = [eval_step(step, before) for step in steps]
        result.append([t.values if t is not None else None for t in targets])
    return result


def check_outcomes(doc, site, width, value):
    alternate = value ^ 1
    for raw, expected in [
        ((site, value, 173), [(site + 1, 2 * value % (1 << width), 173), None]),
        ((site, alternate, 173), [None, (site, alternate, 173)]),
        ((site + 1, value, 173), [None, None]),
    ]:
        assert successors(doc, [raw]) == [expected]
    assert doc.unmodeled == (Gap(site + 1, "unsupported"),)


def block(payload):
    return CID("base32", 1, "dag-cbor", multihash.digest(payload, "sha2-256")), payload


def frame(data):
    return varint.encode(len(data)) + data


def generated_car(roots, blocks):
    """Frame independently. The transport is not tested only on its oracle's writer."""
    header = dag_cbor.encode({"version": 1, "roots": roots})
    return frame(header) + b"".join(frame(bytes(cid) + data) for cid, data in blocks)


def observed(value):
    if isinstance(value, CID):
        return {"link": bytes(value).hex()}
    if isinstance(value, bytes):
        return {"bytes": value.hex()}
    if isinstance(value, list):
        return [observed(item) for item in value]
    if isinstance(value, dict):
        return {key: observed(item) for key, item in value.items()}
    return value


def block_event(cid, payload):
    value = dag_cbor.decode(payload)
    typed = None
    if isinstance(value, list) and value[:1] == ["ayxg-cbor-v1"]:
        typed = decode_document(payload)["expression_dag"]
    return {"kind": "block", "cid": bytes(cid).hex(), "payload": payload.hex(),
            "value": observed(value), "typed": typed}


def root_event(cid):
    return {"kind": "root", "cid": bytes(cid).hex()}


def normalized_roots(graph, declarations):
    """Compare typed roots independently of node numbering and name/index choice."""
    checked = []
    names = [d["name"] for d in declarations]
    for raw in graph["nodes"]:
        node = dict(raw)
        if node["op"] == "var" and "name" in node:
            node["index"] = names.index(node.pop("name"))
        node["args"] = [checked[i] for i in raw["args"]]
        checked.append(node)
    return [checked[i] for i in graph["roots"]]


def verified_events(data):
    roots, blocks = ipld_car.decode(data)
    events = [root_event(cid) for cid in roots]
    for cid, payload in blocks:
        payload = bytes(payload)
        if multihash.digest(payload, cid.hashfun) != cid.digest:
            raise ValueError("CID digest mismatch")
        events.append(block_event(cid, payload))
    return events


def write_with_lean(executable, *args):
    run = subprocess.run([executable, *args], capture_output=True, text=True, timeout=30)
    assert run.returncode == 0, (args, run.returncode, run.stdout, run.stderr)


def check_typed_archive(data, physical):
    """Python independently consumes each block emitted from hydrated Lean terms."""
    roots, blocks = ipld_car.decode(data)
    blocks = [(cid, bytes(raw)) for cid, raw in blocks]
    assert list(roots) == [cid for cid, _ in blocks]
    originals = [(cid, decode_document(raw)) for cid, raw in physical
                 if isinstance(value := dag_cbor.decode(raw), list) and value[:1] == ["ayxg-cbor-v1"]]
    decoded = {}
    for (old_cid, original), (cid, raw) in zip(originals, blocks, strict=True):
        assert block(raw)[0] == cid
        doc = decode_document(raw)
        assert doc["payload"] == original["payload"]
        decls = doc["payload"]["declarations"]
        assert normalized_roots(doc["expression_dag"], decls) == normalized_roots(original["expression_dag"], decls)
        assert encode_document(doc) == raw
        decoded[bytes(old_cid)] = model_schema.loads(raw, Program)
    return decoded


def roundtrip(executable, models, multi_root, reverse, repeat):
    contents = [block(model_schema.dumps(doc)) for doc in models]
    index = block(dag_cbor.encode([cid for cid, _ in contents]))
    roots = [index[0], contents[-1][0]] if multi_root else [index[0]]
    physical = [index, *contents]
    if reverse:
        physical.reverse()
    if repeat:
        physical.append(contents[0])
    data = generated_car(roots, physical)
    assert bytes(ipld_car.encode(roots, physical)) == data
    expected = verified_events(data)
    assert expected == ([root_event(cid) for cid in roots] +
                        [block_event(cid, payload) for cid, payload in physical])

    # A different *valid* IPLD value under the original CID must fail the
    # digest check even when its framing and complete DAG-CBOR decoding work.
    cid, _ = physical[-1]
    wrong_hash = generated_car(roots, [*physical[:-1], (cid, dag_cbor.encode("other payload"))])
    # Correct hashes on malformed DAG-CBOR exercise a callback-raised error.
    invalid_value = block(b"\xf7")
    bad_callback = generated_car([invalid_value[0]], [invalid_value])
    # A valid transport and native IPLD value can still be an invalid AYXG DAG.
    cross_reference = dag_cbor.decode(contents[0][1])
    cross_reference[6].append(len(cross_reference[5]))  # Even an empty graph rejects this root.
    invalid_model = block(dag_cbor.encode(cross_reference))
    bad_semantics = generated_car([invalid_model[0]], [invalid_model])
    corrupt = {
        "wrong hash": wrong_hash, "truncated block": data[:-1], "bad header": b"\x00",
        "trailing varint": data + b"\x80", "bad IPLD": bad_callback, "bad AYXG root": bad_semantics,
    }
    for name, bad in corrupt.items():
        try:
            verified_events(bad)
        except Exception:
            pass
        else:
            raise AssertionError(f"independent oracle accepted {name}")

    with tempfile.TemporaryDirectory() as directory:
        paths = []
        for number, archive in enumerate([data, *corrupt.values()]):
            path = Path(directory) / f"{number}.car"
            path.write_bytes(archive)
            paths.append(path)
        run = subprocess.run([executable, *paths], capture_output=True, text=True, timeout=15)
        indexed = Path(directory) / "from-indexed.car"
        typed = Path(directory) / "from-typed.car"
        write_with_lean(executable, "--rewrite", paths[0], indexed, typed)
        assert indexed.read_bytes() == data
        assert verified_events(indexed.read_bytes()) == expected
        from_terms = check_typed_archive(typed.read_bytes(), physical)
    assert run.returncode == 0, (run.returncode, run.stderr)
    reports = [json.loads(line) for line in run.stdout.splitlines()]
    assert len(reports) == len(paths)
    delivered = reports[0]["events"]
    assert len(delivered) == len(expected)
    for actual, oracle in zip(delivered, expected, strict=True):
        if oracle["kind"] == "root" or oracle["typed"] is None:
            assert actual == oracle
        else:
            assert actual | {"typed": oracle["typed"]} == oracle
            declarations = loads(bytes.fromhex(oracle["payload"]))["declarations"]
            assert normalized_roots(actual["typed"], declarations) == normalized_roots(oracle["typed"], declarations)
    for case, row in zip(corrupt, reports[1:], strict=True):
        assert isinstance(row.get("error"), str) and row["error"], (case, row)

    # Reassemble the logical CID graph solely from what Lean delivered.
    by_cid = {event["cid"]: event for event in delivered if event["kind"] == "block"}
    links = dag_cbor.decode(bytes.fromhex(by_cid[bytes(index[0]).hex()]["payload"]))
    assert links == [cid for cid, _ in contents]
    recovered = []
    for original, cid in zip(models, links, strict=True):
        event = by_cid[bytes(cid).hex()]
        wire = bytes.fromhex(event["payload"])
        restored = model_schema.loads(wire, Program)
        assert restored == original
        assert model_schema.dumps(restored) == wire
        assert hashlib.sha256(wire).digest() == cid.raw_digest
        recovered.append((restored, from_terms[bytes(cid)]))
    return recovered


def main(executable):
    with tempfile.TemporaryDirectory() as directory:
        destination = Path(directory) / "existing.car"
        sentinel = generated_car([], [])
        destination.write_bytes(sentinel)
        write_with_lean(executable, "--reject-writes", destination)
        assert destination.read_bytes() == sentinel
        closed = Path(directory) / "existing.car.closed"
        cid, payload = block(dag_cbor.encode("valid"))
        assert closed.read_bytes() == generated_car([cid], [(cid, payload)])
        assert set(Path(directory).iterdir()) == {destination, closed}

    with tempfile.TemporaryDirectory() as directory:
        source, rewritten = (Path(directory) / name for name in ("python.cbor", "lean.cbor"))
        records = schema_examples(car_schema, "Record")
        for record in records:
            model_schema.dump(record, source)
            write_with_lean(executable, "--schema-rewrite", source, rewritten)
            assert model_schema.load(rewritten, type(record)) == record
            assert rewritten.read_bytes() == source.read_bytes()
    print(f"{len(records)} schema-derived models round-tripped byte for byte through Python and Lean.")

    @settings(max_examples=24, derandomize=True, deadline=None)
    @given(st.sampled_from([1, 8, 64, 65, 128, 257]), st.integers(0, 2**257 - 1))
    @example(257, 2**256 + 42)
    @example(2**65, 42)
    def lean_origin(width, value):
        # Only two numbers go into Lean. Build the expected indexed graph and
        # archive independently in Python, including repeated roots and operands.
        sort = {"kind": "bv", "width": width}
        expected_document = {
            "schema": "ayxg-artifact-dag-v1",
            "expression_dag": {"encoding": "typed-expr-roots-dag-v1", "nodes": [
                {"op": "bv_lit", "sort": sort, "args": [],
                 "value": value if value.bit_length() <= width else value % (1 << width)},
                {"op": "bv_add", "sort": sort, "args": [0, 0]},
            ], "roots": [0, 1, 0]},
            "payload": {"declarations": [], "terms": [{"$expr": i} for i in range(3)]},
        }
        cid, raw = block(encode_document(expected_document))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "lean-authored.car"
            write_with_lean(executable, "--fresh", path, str(width), str(value))
            actual = path.read_bytes()
        assert actual == bytes(ipld_car.encode([cid], [(cid, raw)]))
        assert verified_events(actual) == [root_event(cid), block_event(cid, raw)]
        terms = loads(raw)["terms"]
        assert terms[0] is terms[2] and terms[1].args[0] is terms[1].args[1]

    @settings(max_examples=40, derandomize=True, deadline=None)
    @given(st.lists(st.sampled_from([1, 8, 64, 65, 128, 257]), min_size=1, max_size=4),
           st.integers(0, 2**40), st.booleans(), st.booleans(), st.booleans())
    @example([257, 8], 513, True, True, True)
    def property_test(widths, seed, multi_root, reverse, repeat):
        parameters = [(0x4000 + index * 16 + seed % 8, width,
                       ((1 << (width - 1)) | seed) % (1 << width)) for index, width in enumerate(widths)]
        recovered = roundtrip(executable, [model(*params) for params in parameters], multi_root, reverse, repeat)
        for (doc, native), params in zip(recovered, parameters, strict=True):
            successful, faulting = doc.local_edges
            assert successful.summary.guard.args[0] is faulting.summary.guard.args[0]
            check_outcomes(doc, *params)
            check_outcomes(native, *params)

    @settings(max_examples=32, derandomize=True, deadline=None)
    @given(programs(), st.booleans())
    def program_roundtrip(case, reverse):
        original, valuations = case
        (restored, native), = roundtrip(executable, [original], False, reverse, False)
        assert successors(original, valuations) == successors(restored, valuations) == successors(native, valuations)
        for edge in restored.local_edges:
            if isinstance(edge.summary.target, Symbolic):
                assert edge.summary.target.value is edge.summary.mirrored_pc

    property_test()
    program_roundtrip()
    lean_origin()
    check_writer_cases(executable)
    print("Bidirectional CAR and AYXG parity passed for model archives, Lean-authored terms, "
          "canonical IPLD values and scoped expressions.")


if __name__ == "__main__":
    main(sys.argv[1])
