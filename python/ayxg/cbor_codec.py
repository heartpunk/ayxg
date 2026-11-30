"""Canonical, indexed DAG-CBOR for an AYXG artifact. See notes/cbor-v1.md."""

from __future__ import annotations

import math
from collections.abc import Callable
from itertools import pairwise
from typing import Any

from .codec import SCHEMA, _hydrate_document, from_document, to_document
from .expr import TermSort, TypedExpr

VERSION = "ayxg-cbor-v1"
ENCODING = "typed-expr-roots-dag-v1"
SORTS = (
    ("bool", ()),
    ("bv", ("width",)),
    ("array", ("index_width", "value_width")),
    ("fp", ("exponent_bits", "significand_bits")),
    ("rm", ()),
)
SORT_TAG = {kind: i for i, (kind, _) in enumerate(SORTS)}
BASE_FIELDS = {"op", "sort", "args"}
MAX_INT = (1 << 64) - 1
MIN_INT = -(1 << 64)


def _list(value: Any, field: str) -> list:
    if type(value) is not list:
        raise ValueError(f"{field} must be an array")
    return value


def _index(index: Any, length: int, field: str) -> int:
    if type(index) is not int or not 0 <= index < length:
        raise ValueError(f"invalid {field} index {index!r}")
    return index


def _pack_int(n: int) -> int | list:
    if MIN_INT <= n <= MAX_INT:
        return n
    magnitude = abs(n)
    return [-3, int(n < 0), magnitude.to_bytes((magnitude.bit_length() + 7) // 8, "big")]


def _wide_int(value: list) -> int:
    if type(value[0]) is not int or value[0] != -3:
        raise ValueError("invalid wide integer tag")
    sign, magnitude = value[1:]
    if type(sign) is not int or sign not in (0, 1) or type(magnitude) is not bytes or not magnitude or magnitude[0] == 0:
        raise ValueError("invalid wide integer sign or magnitude")
    result = int.from_bytes(magnitude, "big") * (-1 if sign else 1)
    if MIN_INT <= result <= MAX_INT:
        raise ValueError("wide integer is in native range")
    return result


def _sort_tuple(sort: Any) -> tuple[int, ...]:
    term = TermSort.from_data(sort)
    tag = SORT_TAG[term.kind]
    return (tag, *(sort[k] for k in SORTS[tag][1]))


def _sort_object(row: Any) -> dict:
    _list(row, "sort")
    if not row:
        raise ValueError("empty sort")
    kind, fields = SORTS[_index(row[0], len(SORTS), "sort tag")]
    if len(row) != len(fields) + 1:
        raise ValueError("invalid sort arity")
    dimensions = [_wide_int(n) if isinstance(n, list) and len(n) == 3 and n[0] == -3 else n
                  for n in row[1:]]
    sort = {"kind": kind, **dict(zip(fields, dimensions))}
    TermSort.from_data(sort)
    return sort


def _shape(obj: dict) -> tuple[str, ...]:
    if any(type(key) is not str for key in obj):
        raise ValueError("object keys must be text")
    return tuple(sorted(obj))


def _ordered(rows: Any, key: Callable, field: str) -> list:
    values = [key(row) for row in _list(rows, field)]
    if any(left >= right for left, right in pairwise(values)):
        raise ValueError(f"{field} must be sorted and unique")
    return values


def _text(value: Any) -> str:
    if type(value) is not str:
        raise ValueError("expected text")
    return value


def _scalar(value: Any) -> Any:
    if value is None or type(value) in (str, bool, bytes, int):
        return value
    if type(value) is float and math.isfinite(value):
        return value
    raise ValueError(f"unsupported scalar {type(value).__name__}")


def pack_document(document: dict) -> list:
    """Project an indexed document to IPLD values, retaining its exact node/root IDs."""
    if not isinstance(document, dict) or set(document) != {"schema", "expression_dag", "payload"} or document["schema"] != SCHEMA:
        raise ValueError("expected AYXG artifact DAG")
    dag = document["expression_dag"]
    if not isinstance(dag, dict) or set(dag) != {"encoding", "nodes", "roots"} or dag["encoding"] != ENCODING:
        raise ValueError("expected typed expression roots DAG")
    nodes = _list(dag["nodes"], "nodes")
    roots = [_index(i, len(nodes), "root node") for i in _list(dag["roots"], "roots")]
    shapes: set[tuple[str, ...]] = set()
    names: set[str] = set()
    ops: set[str] = set()
    sorts: set[tuple[int, ...]] = set()

    def collect(value: Any) -> None:
        if isinstance(value, dict):
            if "$expr" in value:
                if len(value) != 1:
                    raise ValueError("invalid expression reference")
                _index(value["$expr"], len(roots), "expression root")
                return
            shapes.add(_shape(value))
            if set(value) == {"name", "sort"} and type(value["name"]) is str:
                names.add(value["name"])
            for child in value.values():
                collect(child)
        elif isinstance(value, list):
            for child in value:
                collect(child)

    rows = []
    for i, node in enumerate(nodes):
        if not isinstance(node, dict) or not BASE_FIELDS <= node.keys():
            raise ValueError("node needs op, sort and args")
        op = _text(node["op"])
        sort = _sort_tuple(node["sort"])
        args = [_index(ref, i, "earlier node") for ref in _list(node["args"], "args")]
        extras = {k: v for k, v in node.items() if k not in BASE_FIELDS}
        ops.add(op)
        sorts.add(sort)
        if "name" in extras:
            names.add(_text(extras["name"]))
        if extras:
            collect(extras)
        rows.append((op, sort, args, extras))
    collect(document["payload"])
    op_ids = {op: i for i, op in enumerate(sorted(ops))}
    sort_ids = {sort: i for i, sort in enumerate(sorted(sorts))}
    shape_ids = {keys: i for i, keys in enumerate(sorted(shapes), 1)}
    name_ids = {name: i for i, name in enumerate(sorted(names))}

    def pack(value: Any) -> Any:
        if isinstance(value, dict):
            if "$expr" in value:
                return [-1, value["$expr"]]
            keys = tuple(sorted(value))
            return [shape_ids[keys], *(pack(value[k]) for k in keys)]
        if isinstance(value, list):
            return [0, *(pack(item) for item in value)]
        if type(value) is int:
            return _pack_int(value)
        if type(value) is str and value in name_ids:
            return [-2, name_ids[value]]
        return _scalar(value)

    wire_nodes = []
    for op, sort, args, extras in rows:
        row = [op_ids[op], sort_ids[sort], args]
        if extras:
            row.append(pack(extras))
        wire_nodes.append(row)
    return [VERSION, list(op_ids), [list(map(_pack_int, sort)) for sort in sort_ids], list(map(list, shape_ids)),
            list(name_ids), wire_nodes, roots, pack(document["payload"])]


def unpack_document(wire: list) -> dict:
    """Validate the native schema and reconstruct its indexed AYXG document."""
    if type(wire) is not list or len(wire) != 8 or wire[0] != VERSION:
        raise ValueError("expected ayxg-cbor-v1")
    _, raw_ops, raw_sorts, raw_shapes, raw_names, raw_nodes, raw_roots, payload = wire
    ops = _ordered(raw_ops, _text, "ops")
    sorts = [_sort_object(sort) for sort in _list(raw_sorts, "sorts")]
    _ordered(sorts, _sort_tuple, "sorts")
    shapes = _ordered(raw_shapes, lambda row: tuple(_ordered(row, _text, "shape keys")), "shapes")
    names = _ordered(raw_names, _text, "names")
    node_rows = _list(raw_nodes, "nodes")
    roots = [_index(i, len(node_rows), "root node") for i in _list(raw_roots, "roots")]

    def unpack(value: Any) -> Any:
        if type(value) is not list:
            if type(value) is int and not MIN_INT <= value <= MAX_INT:
                raise ValueError("wide integer requires a packed magnitude")
            return _scalar(value)
        if not value or type(value[0]) is not int:
            raise ValueError("invalid packed tag")
        tag = value[0]
        if tag == 0:
            return [unpack(v) for v in value[1:]]
        if tag > 0:
            keys = shapes[_index(tag - 1, len(shapes), "shape")]
            if len(value) != len(keys) + 1 or "$expr" in keys:
                raise ValueError("invalid object arity or reserved expression key")
            return {k: unpack(v) for k, v in zip(keys, value[1:])}
        if tag == -1 and len(value) == 2:
            return {"$expr": _index(value[1], len(roots), "expression root")}
        if tag == -2 and len(value) == 2:
            return names[_index(value[1], len(names), "name")]
        if tag == -3 and len(value) == 3:
            return _wide_int(value)
        raise ValueError(f"invalid packed tag or arity: {tag}")

    nodes = []
    for i, row in enumerate(node_rows):
        if type(row) is not list or len(row) not in (3, 4):
            raise ValueError("invalid node arity")
        op = ops[_index(row[0], len(ops), "op")]
        sort = sorts[_index(row[1], len(sorts), "sort")]
        args = [_index(ref, i, "earlier node") for ref in _list(row[2], "args")]
        node = {"op": op, "sort": sort.copy(), "args": args}
        if len(row) == 4:
            extras = unpack(row[3])
            if type(extras) is not dict or not extras or BASE_FIELDS.intersection(extras) or "$expr" in extras:
                raise ValueError("invalid node extras")
            node.update(extras)
        nodes.append(node)
    document = {"schema": SCHEMA,
                "expression_dag": {"encoding": ENCODING, "nodes": nodes, "roots": roots},
                "payload": unpack(payload)}
    # Enforce one wire spelling per indexed document: no unused dictionary entries
    # and no literal alternative for an interned name.
    if pack_document(document) != wire:
        raise ValueError("noncanonical AYXG dictionary or packed value")
    return document


def encode_document(document: dict) -> bytes:
    """Encode an existing indexed document as canonical DAG-CBOR."""
    import dag_cbor
    return dag_cbor.encode(pack_document(document))


def decode_document(data: bytes) -> dict:
    """Decode one native DAG-CBOR artifact; reject trailing bytes."""
    import dag_cbor
    from dag_cbor.decoding import CBORDecodingError
    try:
        value = dag_cbor.decode(data)
    except CBORDecodingError as exc:
        raise ValueError(str(exc)) from exc
    return unpack_document(value)


def dumps(payload: Any) -> bytes:
    """Canonical DAG-CBOR for typed expressions nested in a payload."""
    return encode_document(to_document(payload, canonical_order=True))


def loads(data: bytes) -> Any:
    """Decode native bytes into shared, type-checked AYXG expressions."""
    return from_document(decode_document(data))


def _model_payload(data: bytes) -> tuple[Any, tuple[TypedExpr, ...]]:
    """Check all indexed metadata and hydrate nodes reached by listed roots."""
    document = decode_document(data)
    metadata = {
        "bool_lit": {"value"}, "bv_lit": {"value"}, "rm_lit": {"value"},
        "let_par": {"bindings"}, "zero_extend": {"amount"}, "sign_extend": {"amount"},
        "extract": {"hi", "lo"},
    }
    for node in document["expression_dag"]["nodes"]:
        op = node["op"]
        keys = node.keys() - BASE_FIELDS
        expected = ({"index"} if keys == {"index"} else {"name"}) if op == "var" else metadata.get(op, set())
        if keys != expected:
            raise ValueError(f"invalid metadata for {op}")
        if op == "bv_lit":
            sort, value = node["sort"], node["value"]
            if sort["kind"] != "bv" or type(value) is not int or value < 0 or value.bit_length() > sort["width"]:
                raise ValueError("invalid bit-vector literal sort or value")
        pending = [node[key] for key in keys]
        while pending:
            value = pending.pop()
            if isinstance(value, dict):
                pending.extend(value.values())
            elif isinstance(value, list):
                pending.extend(value)
            elif value is not None and type(value) not in (bool, int, str):
                raise ValueError("field is outside the AYXG expression data domain")
    return _hydrate_document(document, reachable_only=True)
