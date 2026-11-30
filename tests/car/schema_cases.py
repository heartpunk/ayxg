"""Cover each schema field and constructor without a second fixture schema."""

import json
from functools import cache
from pathlib import Path
from typing import get_args

from ayxg.expr import Declaration, TermSort, TypedExpr


def examples(module, root):
    schema = json.loads(Path(__file__).with_name("schema.json").read_text())
    definitions = {row["name"]: row for row in schema["types"]}

    def expression_widths(value):
        if isinstance(value, dict):
            for item in value.values():
                yield from expression_widths(item)
        elif isinstance(value, list):
            if value[:1] == ["expr_bv"]:
                yield value[1]
            else:
                for item in value:
                    yield from expression_widths(item)

    sorts = (TermSort.bool(), TermSort.array(64, 8), TermSort.fp(8, 24), TermSort.rounding_mode(),
             *(TermSort.bv(width) for width in sorted(set(expression_widths(schema)))))
    context = tuple(Declaration(f"register_{index}", sort) for index, sort in enumerate(sorts))
    terms = {sort: TypedExpr.at(index, sort) for index, sort in enumerate(sorts)}
    atoms = {
        "int": (0, -2**129, 2**129), "bool": (False, True), "text": ("", "λ𐌀"),
        "bytes": (b"", b"\x00\xff"), "context": (context,), "decl": context,
        "sort": sorts, "typed_expr": tuple(terms.values()),
        "expr_bool": (TypedExpr.bool_lit(False), TypedExpr.bool_lit(True), terms[TermSort.bool()]),
    }

    def fields(record_type, layout):
        variants = {name: values(as_key(typ)) for name, typ in layout}
        baseline = {name: choices[0] for name, choices in variants.items()}
        yield record_type(**baseline)
        for name, choices in variants.items():
            for choice in choices[1:]:
                yield record_type(**(baseline | {name: choice}))

    def as_key(typ):
        return tuple(map(as_key, typ)) if isinstance(typ, list) else typ

    seen = set()

    @cache
    def values(typ):
        if isinstance(typ, tuple):
            head, item = typ
            if head == "expr_bv":
                return (TypedExpr.bv_lit(item, 0), TypedExpr.bv_lit(item, (1 << min(item, 257)) - 1),
                        terms[TermSort.bv(item)])
            children = values(item)
            if head == "list":
                return ((), *((child,) for child in children), (children[0], children[0]))
            if head == "option":
                return (None, *children)
            raise ValueError(f"missing fixture generator for {typ!r}")
        if typ in atoms:
            return atoms[typ]
        seen.add(typ)
        definition = definitions[typ]
        record_type = getattr(module, typ)
        if "fields" in definition:
            return tuple(fields(record_type, definition["fields"]))
        return tuple(value for arm, variant in zip(get_args(record_type), definition["cases"], strict=True)
                     for value in fields(arm, variant["fields"]))

    generated = values(root)
    assert seen == definitions.keys(), f"schema definitions missing from {root}: {definitions.keys() - seen}"
    return generated
