"""Canonical native-wire tests, runnable by Bazel or unittest."""
import copy
from dataclasses import dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Annotated, Literal
import unittest

import dag_cbor

from ayxg import Declaration, TermSort, TypedExpr
from ayxg import cbor_codec as codec
from ayxg import model_schema
from ayxg.codec import to_document


@dataclass(frozen=True)
class Direct:
    address: int
    kind: Literal["direct"] = field(init=False, default="direct")


@dataclass(frozen=True)
class Symbolic:
    expression: Annotated[TypedExpr, TermSort.bv(64)]
    kind: Literal["symbolic"] = field(init=False, default="symbolic")


@dataclass(frozen=True)
class Model:
    op: str
    sort: str
    guard: Annotated[TypedExpr, TermSort.bool()]
    targets: tuple[Direct | Symbolic, ...]


class NativeCodecTest(unittest.TestCase):
    def test_derived_model_schema(self):
        address = TypedExpr.bv_lit(64, 42)
        guard = TypedExpr.binary("eq", address, address)
        model = Model("jump", "control", guard, (Direct(42), Symbolic(address)))
        with TemporaryDirectory() as directory:
            path = Path(directory) / "model.cbor"
            model_schema.dump(model, path)
            loaded = model_schema.load(path, Model)
            self.assertEqual(loaded, model)
            self.assertIs(loaded.guard.args[0], loaded.targets[1].expression)
        payload = codec.loads(model_schema.dumps(model))
        for changes in ({"guard": address}, {"targets": [{"kind": "missing"}]}, {"unexpected": 1}):
            raw = codec.encode_document(to_document(payload | changes, expression_dicts=False))
            with self.assertRaises(ValueError):
                model_schema.loads(raw, Model)

    def test_all_sorts_and_lexical_bindings(self):
        width = 256
        n = (1 << width) - 1
        v = TypedExpr.bv_lit(width, n)
        decl = Declaration("x", TermSort.bv(width))
        var = TypedExpr.from_data({"op": "var", "sort": decl.sort.to_data(), "name": "x"})
        bound = TypedExpr.from_data({"op": "let_par", "sort": decl.sort.to_data(),
                                     "bindings": [decl.to_data()], "args": [v, var]})
        terms = [bound, var, var]
        for i, sort in enumerate([TermSort.bool(), TermSort.array(64, 8),
                                  TermSort.fp(8, 24), TermSort.rounding_mode()]):
            terms.append(TypedExpr.from_data({"op": "var", "sort": sort.to_data(), "name": f"x{i}"}))
        raw = codec.dumps({"decl": decl.to_data(), "terms": terms})
        packed = dag_cbor.decode(raw)
        self.assertEqual(packed[2], [[0], [1, 256], [2, 64, 8], [3, 8, 24], [4]])
        decoded = codec.loads(raw)
        self.assertEqual(decoded["terms"], terms)
        self.assertIs(decoded["terms"][1], decoded["terms"][2])
        self.assertEqual(codec.dumps(decoded), raw)

    def test_explicit_sharing_root_identity_and_map_order(self):
        v = TypedExpr.bv_lit(129, (1 << 126) + 77)
        e = TypedExpr.binary("eq", v, v)
        p = {"e": e, "v": v}
        self.assertEqual(codec.dumps(p), codec.dumps(dict(reversed(p.items()))))
        doc = to_document(p)
        dag = doc["expression_dag"]
        # Include a duplicate, unused root and an unreachable node.
        dag["roots"].append(dag["roots"][0])
        dag["nodes"].append(dict(dag["nodes"][0]))
        raw = codec.encode_document(doc)
        self.assertEqual(codec.decode_document(raw), doc)
        self.assertEqual(codec.encode_document(codec.decode_document(raw)), raw)
        decoded = codec.loads(raw)
        self.assertIs(decoded["e"].args[0], decoded["v"])
        self.assertIs(decoded["e"].args[0], decoded["e"].args[1])

    def test_dense_sparse_and_scalar_boundaries(self):
        ns = [-2**256, -2**64-1, -2**64, 2**64-1, 2**64, 2**256]
        for version, assignments in [(1, [{"name": "r", "value": 1}]), (2, [])]:
            payload = {"schema": f"wruh-fresh-instructions-v{version}",
                       "simultaneous_update": assignments, "numbers": ns,
                       "tags": [-3, 0, b"\x01"], "native": [0.5, True, None, {}, "", "名"]}
            self.assertEqual(codec.loads(codec.dumps(payload)), payload)
        huge_sort = TermSort.bv(1 << 65)
        term = TypedExpr.from_data({"op": "var", "sort": huge_sort.to_data(), "index": 0})
        self.assertEqual(codec.loads(codec.dumps(term)), term)
        huge_literal = TypedExpr.bv_lit(1 << 65, 1)
        self.assertEqual(codec.loads(codec.dumps(huge_literal)), huge_literal)
        bad_width = codec.pack_document(to_document(huge_literal))
        bad_width[2][0][1][0] = -3.0
        with self.assertRaises(ValueError):
            codec.unpack_document(bad_width)
        self.assertEqual(dag_cbor.decode(codec.dumps(ns))[-1],
                         [0, [-3, 1, (2**256).to_bytes(33, "big")],
                          [-3, 1, (2**64+1).to_bytes(9, "big")], -2**64, 2**64-1,
                          [-3, 0, (2**64).to_bytes(9, "big")],
                          [-3, 0, (2**256).to_bytes(33, "big")]])

    def test_reject_aliases_malformed_references_and_garbage(self):
        leaf = TypedExpr.from_data({"op": "var", "sort": {"kind": "bool"}, "name": "a"})
        doc = to_document({"v": leaf, "name": "a"})
        valid = codec.pack_document(doc)
        def rejected(mutate):
            candidate = copy.deepcopy(valid)
            mutate(candidate)
            with self.assertRaises(ValueError):
                codec.unpack_document(candidate)
        rejected(lambda w: w[1].append("zz_unused"))
        rejected(lambda w: w[4].append("zz_unused"))
        rejected(lambda w: w[5][0][2].append(0))
        rejected(lambda w: w[6].append(True))
        rejected(lambda w: w[7].__setitem__(1, "a"))
        for v in ([-1, 8], [-2, -1], [-3, 0, b"\0\1"], [-3, 1, b"\1"],
                  [-3, True, b"x"], [True], [99], {"$expr": 0}):
            rejected(lambda w: w.__setitem__(7, v))
        loose = copy.deepcopy(doc)
        loose["payload"] = {"$expr": 0, "unexpected": 0}
        with self.assertRaises(ValueError):
            codec.encode_document(loose)
        with self.assertRaises(ValueError):
            codec.decode_document(dag_cbor.encode(valid) + b"\0")

    def test_deep_dag_is_linear(self):
        root = TypedExpr.bool_lit(True)
        for _ in range(2000):
            root = TypedExpr.binary("bool_and", root, root)
        raw = codec.dumps(root)
        self.assertEqual(len(codec.decode_document(raw)["expression_dag"]["nodes"]), 2001)
        decoded = codec.loads(raw)
        for _ in range(2000):
            self.assertIs(decoded.args[0], decoded.args[1])
            decoded = decoded.args[0]
        self.assertIs(decoded.value, True)


if __name__ == "__main__":
    unittest.main()
