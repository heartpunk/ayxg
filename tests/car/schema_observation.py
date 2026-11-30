"""Expected native Lean observations of Python model values, without CBOR."""

from dataclasses import fields, replace
from struct import pack

from ayxg.codec import typed_expr_roots_dag
from ayxg.expr import Declaration


def _named_fields(record):
    return {field.metadata.get("alias", field.name): getattr(record, field.name)
            for field in fields(record)}


def _indexed(term, context):
    if term.op == "var" and term.name is not None:
        index = next(i for i, decl in enumerate(context) if decl.name == term.name)
        return replace(term, name=None, index=index)
    if not term.args:
        return term
    if term.op == "let_par":
        *rhs, body = term.args
        return replace(term, args=(*(_indexed(arg, context) for arg in rhs),
                                   _indexed(body, (*term.bindings, *context))))
    return replace(term, args=tuple(_indexed(arg, context) for arg in term.args))


def expected_observation(layout, record):
    """Observe fields and constructors in the shape of Lean's derived ToJson."""
    context_field = layout.get("context_field")
    root_context = _named_fields(record)[context_field] if context_field is not None else ()

    def named(raw_fields, values, *, optional_suffix=False):
        result = {}
        for field in raw_fields:
            key = field["name"]
            value = values[key]
            if optional_suffix and key.endswith("?"):
                if value is None:
                    continue
                result[key.rstrip("?")] = observe(field["layout"]["item"], value)
            else:
                result[key] = observe(field["layout"], value)
        return result

    def observe(item, value):
        kind = item["kind"]
        if kind in ("int", "nat", "bv", "bool", "text"):
            return value
        if kind == "null":
            return None
        if kind == "bytes":
            return list(value)
        if kind == "float":
            return int.from_bytes(pack(">d", value), "big")
        if kind in ("sort", "declaration"):
            return value.to_data()
        if kind == "expr":
            context = item["context"]
            declarations = root_context if context is None else tuple(map(Declaration.from_data, context))
            return typed_expr_roots_dag((_indexed(value, declarations),))
        if kind == "option":
            return None if value is None else observe(item["item"], value)
        if kind == "list":
            return [observe(item["item"], element) for element in value]
        if kind == "pair":
            return [observe(child, element) for child, element in zip(item["items"], value, strict=True)]
        if kind == "record":
            return named(item["fields"], _named_fields(value), optional_suffix=True)
        if kind == "sum":
            values = _named_fields(value)
            tag = values[item["discriminator"]]
            case = next(case for case in item["cases"] if case["tag"] == tag)
            return {tag: named(case["fields"], values)} if case["fields"] else tag
        raise AssertionError(f"no observation for Lean layout {kind!r}")

    return observe(layout, record)
