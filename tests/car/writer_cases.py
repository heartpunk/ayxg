"""Independent oracle checks for the Lean DAG-CBOR and indexed writers."""

from pathlib import Path
import subprocess
import sys
import tempfile

import dag_cbor
from hypothesis import example, given, settings, strategies as st
import ipld_car
from multiformats import CID, multihash

from ayxg import Declaration, QFAbvContext, QFAbvValuation, eval_expr
from ayxg.cbor_codec import MAX_INT, MIN_INT, decode_document, encode_document
from ayxg.codec import SCHEMA, from_document
from ayxg.qfabv import BVSort


def _block(data):
    return CID("base32", 1, "dag-cbor", multihash.digest(data, "sha2-256")), data


_text = st.text(st.characters(exclude_categories=("Cs",)), max_size=16)
_scalar = st.one_of(st.none(), st.booleans(), st.integers(MIN_INT, MAX_INT),
                    st.floats(allow_nan=False, allow_infinity=False, width=64),
                    st.binary(max_size=32), _text)
_values = st.recursive(
    _scalar,
    lambda child: st.one_of(st.lists(child, max_size=4), st.dictionaries(_text, child, max_size=4)),
    max_leaves=10,
)


def _scoped_document(shadow):
    sort = {"kind": "bv", "width": 8}
    declarations = [{"name": name, "sort": sort} for name in ("before_x", "x")]
    bindings = [{"name": name, "sort": sort} for name in ("x", "copy")]
    nodes = [
        {"op": "var", "sort": sort, "args": [], "name": "x"},
        {"op": "bv_lit", "sort": sort, "args": [], "value": shadow},
        {"op": "bv_add", "sort": sort, "args": [0, 0]},
        {"op": "var", "sort": sort, "args": [], "name": "copy"},
        {"op": "bv_add", "sort": sort, "args": [2, 3]},
        {"op": "let_par", "sort": sort, "args": [1, 0, 4], "bindings": bindings},
        # This node is unreachable and must remain in the indexed rewrite.
        {"op": "bool_lit", "sort": {"kind": "bool"}, "args": [], "value": False},
    ]
    return {"schema": SCHEMA,
            "expression_dag": {"encoding": "typed-expr-roots-dag-v1", "nodes": nodes, "roots": [2, 5, 2]},
            "payload": {"declarations": declarations, "terms": [{"$expr": i} for i in range(3)],
                        "metadata": {"bytes": b"\x00\xff", "negative_zero": -0.0}}}


def _check_scope(document, expected, outer):
    payload = from_document(document)
    context = QFAbvContext(tuple(Declaration.from_data(d) for d in payload["declarations"]))
    state = QFAbvValuation(context, (255 - outer, outer))
    terms = payload["terms"]
    assert terms[0] is terms[2]
    assert terms[0].args[0] is terms[0].args[1]
    assert tuple(eval_expr(context.expression(term, BVSort(8)), state) for term in terms) == expected


def check_writer_cases(executable):
    @settings(max_examples=24, derandomize=True, deadline=None)
    @given(_values, st.integers(0, 255), st.integers(0, 255), st.booleans())
    @example({"z": [None, {"𝄞": b"", "q": True}], "é": -0.0}, 13, 27, True)
    def check(value, shadow, outer, reverse):
        document = _scoped_document(shadow)
        model = _block(encode_document(document))
        # UTF-8 length orders these keys differently from Unicode lexicographic
        # order. Float and native integer boundary bytes are compared exactly.
        generic = _block(dag_cbor.encode({
            "界": [model[0], value, b"\x00\xff"],
            "aaaa": [MIN_INT, -257, -256, -25, -24, 23, 24, 255, 256, MAX_INT],
            "é": [-0.0, 0.0, float.fromhex("0x0.0000000000001p-1022"), sys.float_info.max],
            "z": [model[0], "e\u0301", "x\0y", []],
            "e\u0301": {"": {}, "😀": False},
        }))
        roots = [generic[0], model[0], generic[0]]
        physical = [model, generic] if reverse else [generic, model]
        original = bytes(ipld_car.encode(roots, physical))
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "source.car"
            indexed = Path(directory) / "indexed.car"
            typed = Path(directory) / "typed.car"
            source.write_bytes(original)
            run = subprocess.run([executable, "--rewrite", source, indexed, typed],
                                 capture_output=True, text=True, timeout=30)
            assert run.returncode == 0, (run.returncode, run.stdout, run.stderr)
            assert indexed.read_bytes() == original
            typed_roots, typed_blocks = ipld_car.decode(typed.read_bytes())
            (typed_cid, raw), = typed_blocks
            typed_roots = list(typed_roots)

        typed_data = bytes(raw)
        assert typed_roots == [typed_cid] and _block(typed_data)[0] == typed_cid
        rewritten = decode_document(typed_data)
        assert encode_document(rewritten) == typed_data
        assert dag_cbor.encode(rewritten["payload"]) == dag_cbor.encode(document["payload"])
        assert all(node["op"] != "bool_lit" for node in rewritten["expression_dag"]["nodes"])
        expected = (2 * outer % 256, (2 * shadow + outer) % 256, 2 * outer % 256)
        _check_scope(document, expected, outer)
        _check_scope(rewritten, expected, outer)

    check()
