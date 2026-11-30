"""Generated AYXG artifact and CARv1 round trips through the production readers."""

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
from ayxg.cbor_codec import decode_document, dumps, loads
from ayxg.expr import TermSort, TypedExpr
from ayxg.qfabv import decode_sort


def model(site, width, value):
    bv = TypedExpr.bv_lit
    op = TypedExpr.binary
    rip = TypedExpr.var("rip", TermSort.bv(64))
    value_reg = TypedExpr.var("value", TermSort.bv(width))
    pc_matches = op("eq", bv(64, site), rip)
    matches = op("eq", value_reg, bv(width, value))
    normal = {
        "source": site, "edge_id": {"static_occurrence_id": site, "outcome_id": 0},
        "summary": {
            "guard": op("bool_and", pc_matches, matches),
            "target": {"kind": "address", "value": site + 1},
            "mirrored_pc": bv(64, site + 1),
            "simultaneous_update": [
                {"name": "rip", "value": bv(64, site + 1)},
                {"name": "value", "value": op("bv_add", value_reg, bv(width, value))},
            ],
        },
    }
    fault = {
        "source": site, "edge_id": {"static_occurrence_id": site, "outcome_id": 1},
        "jumpkind": "Ijk_SigFPE_IntDiv", "fault_kind": "integer_division",
        "summary": {
            "guard": op("bool_and", pc_matches, TypedExpr.negate(matches)),
            "target": {"kind": "error"}, "mirrored_pc": rip, "simultaneous_update": [],
        },
    }
    return {
        "declarations": [{"name": name, "sort": TermSort.bv(w).to_data()} for name, w in
                         [("rip", 64), ("value", width), ("unchanged", 8)]],
        "occurrences": [{"static_occurrence_id": site}, {"static_occurrence_id": site + 1}],
        "local_edges": [normal, fault],
        "unmodeled": [{"static_occurrence_id": site + 1, "reason": "unsupported"}],
    }


def check_outcomes(doc, site, width, value):
    ctx = QFAbvContext(tuple(Declaration(d["name"], TermSort.from_data(d["sort"]))
                             for d in doc["declarations"]))
    steps = []
    for edge in doc["local_edges"]:
        summary = edge["summary"]
        explicit = {entry["name"]: entry["value"] for entry in summary["simultaneous_update"]}
        rhs = tuple(ctx.expression(explicit.get(d.name, TypedExpr.var(d.name, d.sort)),
                                   decode_sort(d.sort)) for d in ctx.declarations)
        steps.append(QFAbvStep(ctx.expression(summary["guard"], BoolSort()), QFAbvUpdate(ctx, ctx, rhs)))
    alternate = value ^ 1
    for raw, expected in [
        ((site, value, 173), [(site + 1, 2 * value % (1 << width), 173), None]),
        ((site, alternate, 173), [None, (site, alternate, 173)]),
        ((site + 1, value, 173), [None, None]),
    ]:
        state = QFAbvValuation(ctx, raw)
        successors = [eval_step(step, state) for step in steps]
        assert [s.values if s is not None else None for s in successors] == expected
    assert doc["unmodeled"] == [{"static_occurrence_id": site + 1, "reason": "unsupported"}]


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
    return ["block", bytes(cid).hex(), payload.hex(), observed(value), typed]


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
    events = [["root", bytes(cid).hex()] for cid in roots]
    for cid, payload in blocks:
        payload = bytes(payload)
        if multihash.digest(payload, cid.hashfun) != cid.digest:
            raise ValueError("CID digest mismatch")
        events.append(block_event(cid, payload))
    return events


def check(executable, widths, seed, multi_root, reverse, repeat):
    models = []
    parameters = []
    for index, width in enumerate(widths):
        # This generates values beyond the DAG-CBOR integer domain at wide widths.
        value = ((1 << (width - 1)) | seed) % (1 << width)
        params = 0x4000 + index * 16 + seed % 8, width, value
        parameters.append(params)
        models.append(model(*params))
    contents = [block(dumps(doc)) for doc in models]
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
    assert expected == ([["root", bytes(cid).hex()] for cid in roots] +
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
    cross_reference[6][0] = len(cross_reference[5])  # First root is outside the node table.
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
    assert run.returncode == 0, (run.returncode, run.stderr)
    reports = [json.loads(line) for line in run.stdout.splitlines()]
    assert len(reports) == len(paths)
    delivered = reports[0]["events"]
    assert len(delivered) == len(expected)
    for actual, oracle in zip(delivered, expected, strict=True):
        if oracle[0] == "root" or oracle[-1] is None:
            assert actual == oracle
        else:
            assert actual[:-1] == oracle[:-1]
            declarations = loads(bytes.fromhex(oracle[2]))["declarations"]
            assert normalized_roots(actual[-1], declarations) == normalized_roots(oracle[-1], declarations)
    for case, row in zip(corrupt, reports[1:], strict=True):
        assert isinstance(row.get("error"), str) and row["error"], (case, row)

    # Reassemble the logical CID graph solely from what Lean delivered.
    by_cid = {event[1]: bytes.fromhex(event[2]) for event in delivered[len(roots):]}
    links = dag_cbor.decode(by_cid[bytes(index[0]).hex()])
    assert links == [cid for cid, _ in contents]
    for original, cid, params in zip(models, links, parameters, strict=True):
        wire = by_cid[bytes(cid).hex()]
        restored = loads(wire)
        assert restored == original
        successful, faulting = restored["local_edges"]
        assert successful["summary"]["guard"].args[0] is faulting["summary"]["guard"].args[0]
        check_outcomes(restored, *params)
        assert dumps(restored) == wire
        assert hashlib.sha256(wire).digest() == cid.raw_digest


def main(executable):
    @settings(max_examples=40, derandomize=True, deadline=None)
    @given(st.lists(st.sampled_from([1, 8, 64, 65, 128, 257]), min_size=1, max_size=4),
           st.integers(0, 2**40), st.booleans(), st.booleans(), st.booleans())
    @example([257, 8], 513, True, True, True)
    def property_test(widths, seed, multi_root, reverse, repeat):
        check(executable, widths, seed, multi_root, reverse, repeat)

    property_test()
    print("CAR and AYXG round trips passed on 40 generated cases and one explicit wide, linked case.")


if __name__ == "__main__":
    main(sys.argv[1])
