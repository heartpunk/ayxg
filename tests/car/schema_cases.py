"""Round-trip every field and variant of the Lean model exposed through lean.py."""

from dataclasses import replace
from pathlib import Path
from sys import argv
from tempfile import TemporaryDirectory
from unittest import TestCase

from lean_py import LeanError, LeanLibrary

from ayxg import cbor_codec, model_schema
from ayxg.expr import Declaration, TermSort, TypedExpr


def fixed_sorts(layout):
    kind = layout["kind"]
    if kind == "expr" and layout["sort"] is not None:
        yield TermSort.from_data(layout["sort"])
    elif kind == "record":
        for field in layout["fields"]:
            yield from fixed_sorts(field["layout"])
    elif kind == "sum":
        for case in layout["cases"]:
            for field in case["fields"]:
                yield from fixed_sorts(field["layout"])
    elif kind in ("list", "option"):
        yield from fixed_sorts(layout["item"])
    elif kind == "pair":
        for item in layout["items"]:
            yield from fixed_sorts(item)


def examples(layout, binding):
    sorts = tuple(dict.fromkeys((TermSort.bool(), TermSort.array(64, 8), TermSort.fp(8, 24),
                                TermSort.rounding_mode(), *fixed_sorts(layout))))
    context = tuple(Declaration(f"register_{index}", sort) for index, sort in enumerate(sorts))
    terms = {sort: TypedExpr.at(index, sort) for index, sort in enumerate(sorts)}
    primitives = {
        "int": (0, -(2**129), 2**129), "nat": (0, 2**129), "bool": (False, True),
        "text": ("", "λ𐌀"), "bytes": (b"", b"\x00\xff"), "float": (-0.0, 1.25),
        "null": (None,), "declaration": context, "sort": sorts,
    }

    def records(record_type, fields, context_field=None):
        selected = []
        for field in fields:
            name = field["name"]
            choices = (context,) if name == context_field else values(field["layout"])
            # Descriptors are wire-keyed. Dataclass aliases preserve Lean names
            # that cannot be spelled as Python identifiers.
            attr = next(key for key, item in record_type.__dataclass_fields__.items()
                        if item.metadata.get("alias", key) == name)
            selected.append((attr, choices))
        baseline = {name: choices[0] for name, choices in selected}
        yield record_type(**baseline)
        for name, choices in selected:
            for choice in choices[1:]:
                yield record_type(**(baseline | {name: choice}))

    def values(item):
        kind = item["kind"]
        if kind in primitives:
            return primitives[kind]
        if kind == "bv":
            return (0, (1 << min(item["width"], 257)) - 1)
        if kind == "expr":
            sort = item["sort"]
            if sort is None:
                return tuple(terms.values())
            sort = TermSort.from_data(sort)
            if sort.kind == "bool":
                return (TypedExpr.bool_lit(False), TypedExpr.bool_lit(True), terms[sort])
            if sort.kind == "bv":
                return (TypedExpr.bv_lit(sort.width, 0),
                        TypedExpr.bv_lit(sort.width, (1 << min(sort.width, 257)) - 1), terms[sort])
            return (terms[sort],)
        if kind == "record":
            return tuple(records(binding.types[item["name"]], item["fields"], item.get("context_field")))
        if kind == "sum":
            return tuple(value for case in item["cases"]
                         for value in records(binding.types[f"{item['name']}.{case['tag']}"], case["fields"]))
        if kind == "list":
            children = values(item["item"])
            return ((), *((value,) for value in children), (children[0], children[0]))
        if kind == "option":
            return (None, *values(item["item"]))
        if kind == "pair":
            left, right = map(values, item["items"])
            return (*((a, right[0]) for a in left), *((left[0], b) for b in right[1:]))
        raise AssertionError(f"unexercised Lean layout {kind!r}")

    return values(layout)


def main(library):
    bridge = LeanLibrary(library, "SchemaBridge")
    layout = bridge.describe_model(None)
    assert isinstance(layout, dict)
    binding = model_schema.bind_lean(layout)
    records = examples(layout, binding)
    with TemporaryDirectory() as directory:
        source = Path(directory) / "python.cbor"
        target = Path(directory) / "lean.cbor"
        for record in records:
            model_schema.dump(record, source)
            bridge.rewrite_model(str(source), str(target))
            assert model_schema.load(target, binding.root) == record
            assert source.read_bytes() == target.read_bytes()

        context = layout["context_field"]
        for record in records:
            try:
                model_schema.dumps(replace(record, **{binding.root._ayxg_context_field: ()}))
            except ValueError as error:
                assert "declared context" in str(error)
                payload = cbor_codec.loads(model_schema.dumps(record)) | {context: []}
                invalid = cbor_codec.dumps(payload)
                with TestCase().assertRaisesRegex(ValueError, "declared context"):
                    model_schema.loads(invalid, binding.root)
                source.write_bytes(invalid)
                with TestCase().assertRaises(LeanError):
                    bridge.rewrite_model(str(source), str(target))
                break
        else:
            raise AssertionError("the schema fixtures did not exercise a free expression reference")
    print(f"{len(records)} Lean-derived records round-tripped byte for byte through Python and Lean.")


if __name__ == "__main__":
    main(*argv[1:])
