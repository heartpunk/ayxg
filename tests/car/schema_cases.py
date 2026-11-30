"""Hypothesis properties derived from the live Lean model layout."""

from dataclasses import dataclass, fields, replace
from json import dumps as json_dumps
from pathlib import Path
from sys import argv
from tempfile import TemporaryDirectory
from unittest import TestCase

from hypothesis import given, note, settings, strategies as st
from lean_py import LeanError, LeanLibrary

from ayxg import cbor_codec, model_schema
from ayxg.expr import Declaration, TermSort, TypedExpr
from programs import term
from schema_observation import expected_observation


@dataclass(frozen=True)
class Focus:
    path: str
    values: st.SearchStrategy
    reference: bool = False

    def map(self, parent, transform):
        return Focus(f"{parent}.{self.path}", transform(self.values), self.reference)


@dataclass(frozen=True)
class Cases:
    values: st.SearchStrategy
    focused: tuple[Focus, ...] = ()


def product(build, members):
    """Compose records and pairs while propagating coverage through each field."""
    ordinary = {name: cases.values for name, cases in members.items()}
    focused = tuple(
        focus.map(name, lambda values: st.builds(build, **(ordinary | {name: values})))
        for name, cases in members.items()
        for focus in cases.focused
    )
    return Cases(st.builds(build, **ordinary), focused)


def expression_sorts(layout):
    kind = layout["kind"]
    if kind == "expr" and layout["sort"] is not None:
        yield TermSort.from_data(layout["sort"])
    elif kind == "record":
        for field in layout["fields"]:
            yield from expression_sorts(field["layout"])
    elif kind == "sum":
        for case in layout["cases"]:
            for field in case["fields"]:
                yield from expression_sorts(field["layout"])
    elif kind in ("list", "option"):
        yield from expression_sorts(layout["item"])
    elif kind == "pair":
        for item in layout["items"]:
            yield from expression_sorts(item)


def model_cases(layout, binding):
    width = st.integers(1, 129)
    fp_width = st.integers(2, 32)
    sorts = st.one_of(
        st.just(TermSort.bool()), st.just(TermSort.rounding_mode()),
        st.builds(TermSort.bv, width), st.builds(TermSort.array, width, width),
        st.builds(TermSort.fp, fp_width, fp_width),
    )
    required = tuple(dict.fromkeys((
        TermSort.bool(), TermSort.bv(8), TermSort.array(3, 8),
        TermSort.fp(8, 24), TermSort.rounding_mode(), *expression_sorts(layout),
    )))
    contexts = st.lists(sorts, max_size=3).flatmap(
        lambda extra: st.permutations((*required, *extra))
    ).flatmap(lambda order: st.lists(st.text(max_size=12), min_size=len(order), max_size=len(order))
              .map(lambda names: tuple(Declaration(f"{i}:{name}", sort) for i, (name, sort) in
                                       enumerate(zip(names, order, strict=True)))))
    context = st.shared(contexts, key="declarations")
    primitives = {
        "int": st.integers(), "nat": st.integers(min_value=0), "bool": st.booleans(),
        "text": st.text(max_size=40), "bytes": st.binary(max_size=48),
        "float": st.floats(allow_infinity=False, allow_nan=False), "null": st.none(),
        "declaration": st.builds(Declaration, st.text(max_size=16), sorts), "sort": sorts,
    }

    def expressions(item):
        sort = None if item["sort"] is None else TermSort.from_data(item["sort"])
        fixed = item["context"]
        declarations = context if fixed is None else st.just(tuple(map(Declaration.from_data, fixed)))

        def from_context(declarations, references_only=False):
            pool = tuple(TypedExpr.at(i, decl.sort) for i, decl in enumerate(declarations))
            if references_only:
                return st.sampled_from([ref for ref in pool if sort is None or ref.sort == sort])
            selected = st.sampled_from(tuple(dict.fromkeys(decl.sort for decl in declarations))) if declarations else sorts
            return term(sort, pool, depth=2) if sort is not None else selected.flatmap(
                lambda chosen: term(chosen, pool, depth=2)
            )

        focused = ()
        if fixed is None:
            focused = (Focus("free-reference", declarations.flatmap(lambda decls: from_context(decls, True)), True),)
        return Cases(declarations.flatmap(from_context), focused)

    def record(record_type, raw_fields, context_field=None):
        attrs = {field.metadata.get("alias", field.name): field.name for field in fields(record_type)}
        return product(record_type, {
            attrs[field["name"]]: Cases(context) if field["name"] == context_field else derive(field["layout"])
            for field in raw_fields
        })

    def derive(item):
        kind = item["kind"]
        if kind in primitives:
            return Cases(primitives[kind])
        if kind == "bv":
            return Cases(st.integers(0, (1 << item["width"]) - 1))
        if kind == "expr":
            return expressions(item)
        if kind == "record":
            return record(binding.type_for(item), item["fields"], item.get("context_field"))
        if kind == "sum":
            arms = {case["tag"]: record(binding.type_for(item, case["tag"]), case["fields"])
                    for case in item["cases"]}
            return Cases(st.one_of(*(arm.values for arm in arms.values())), tuple(
                focus for tag, arm in arms.items()
                for focus in (Focus(tag, arm.values), *(focus.map(tag, lambda values: values)
                                                        for focus in arm.focused))
            ))
        if kind == "list":
            child = derive(item["item"])
            return Cases(st.lists(child.values, max_size=4).map(tuple), (
                Focus("empty", st.just(())),
                Focus("nonempty", st.lists(child.values, min_size=1, max_size=4).map(tuple)),
                *(focus.map("item", lambda values: st.tuples(values)) for focus in child.focused),
            ))
        if kind == "option":
            child = derive(item["item"])
            return Cases(st.none() | child.values, (
                Focus("absent", st.none()), Focus("present", child.values), *child.focused,
            ))
        if kind == "pair":
            left, right = map(derive, item["items"])
            return product(lambda left, right: (left, right), {"left": left, "right": right})
        raise AssertionError(f"no Hypothesis strategy for Lean layout {kind!r}")

    return derive(layout)


def main(library):
    bridge = LeanLibrary(library, "SchemaBridge")
    layout = bridge.describe_model(None)
    binding = model_schema.bind_lean(
        layout, describe_at=lambda decls: bridge.describe_model_at(json_dumps(decls, ensure_ascii=False)),
    )
    cases = model_cases(layout, binding)
    checks = TestCase()
    checks.maxDiff = 6000
    total = 0
    observed = 0

    with TemporaryDirectory() as directory:
        source, target, rewritten = (
            Path(directory) / name for name in ("python.cbor", "lean.cbor", "python-again.cbor")
        )

        def round_trip(record, invalid_context=False):
            nonlocal total
            model_schema.dump(record, source)
            bridge.rewrite_model(str(source), str(target))
            read_back = model_schema.load(target, binding.root)
            assert read_back == record
            model_schema.dump(read_back, rewritten)
            assert source.read_bytes() == target.read_bytes() == rewritten.read_bytes()
            total += 1

            if invalid_context:
                context = layout["context_field"]
                attr = next(field.name for field in fields(record) if field.metadata.get("alias", field.name) == context)
                with checks.assertRaisesRegex(ValueError, "declared context"):
                    model_schema.dumps(replace(record, **{attr: ()}))
                payload = cbor_codec.loads(source.read_bytes()) | {context: []}
                invalid = cbor_codec.dumps(payload)
                with checks.assertRaisesRegex(ValueError, "declared context"):
                    model_schema.loads(invalid, binding.root)
                source.write_bytes(invalid)
                with checks.assertRaises(LeanError):
                    bridge.rewrite_model(str(source), str(target))

        def observe(record, descriptor, read):
            nonlocal observed
            model_schema.dump(record, source)
            checks.assertEqual(read(str(source)), expected_observation(descriptor, record))
            observed += 1

        @settings(max_examples=200)
        @given(record=cases.values)
        def arbitrary_round_trip(record):
            round_trip(record)

        arbitrary_round_trip()

        @settings(max_examples=100)
        @given(record=cases.values)
        def arbitrary_observation(record):
            observe(record, layout, bridge.observe_model)

        arbitrary_observation()

        for focus in cases.focused:
            @settings(max_examples=30)
            @given(record=focus.values)
            def focused_round_trip(record):
                note(focus.path)
                round_trip(record, invalid_context=focus.reference)

            focused_round_trip()

            @settings(max_examples=20)
            @given(record=focus.values)
            def focused_observation(record):
                note(focus.path)
                observe(record, layout, bridge.observe_model)

            focused_observation()

        def check_expression_alias(record, field, alias, canonical):
            expected = replace(record, **{field: canonical})
            normalized = model_schema.dumps(expected)
            model_schema.dump(replace(record, **{field: alias}), source)
            assert source.read_bytes() == normalized
            assert model_schema.load(source, binding.root) == expected
            assert bridge.observe_model(str(source)) == expected_observation(layout, expected)

            raw = cbor_codec.loads(normalized) | {field: alias}
            source.write_bytes(cbor_codec.dumps(raw))
            assert model_schema.load(source, binding.root) == expected
            assert bridge.observe_model(str(source)) == expected_observation(layout, expected)
            bridge.rewrite_model(str(source), str(target))
            assert target.read_bytes() == normalized

        @settings(max_examples=50)
        @given(record=cases.values, data=st.data())
        def named_and_positional_references(record, data):
            bool_sort = TermSort.bool()
            field = type(record)._ayxg_context_field
            context = getattr(record, field)
            index, declaration = data.draw(
                st.sampled_from([(i, decl) for i, decl in enumerate(context) if decl.sort == bool_sort])
            )
            declaration = replace(declaration, name=declaration.name + "\0shadow")
            record = replace(record, **{field: (*context[:index], declaration, *context[index + 1:])})
            named, positional = TypedExpr.var(declaration.name, bool_sort), TypedExpr.at(index, bool_sort)
            # The shared named node in the RHS denotes the outer slot. In the
            # body, the same node denotes the inner slot at position zero.
            scoped_named = TypedExpr.let_par((declaration,), (named,), named)
            scoped_positional = TypedExpr.let_par((declaration,), (positional,), TypedExpr.at(0, bool_sort))
            check_expression_alias(record, "guard", named, positional)
            check_expression_alias(record, "guard", scoped_named, scoped_positional)

            document = cbor_codec.decode_document(source.read_bytes())
            let_node = next(node for node in document["expression_dag"]["nodes"] if node["op"] == "let_par")
            binding_decl = let_node["bindings"][0]
            for bad_decl in (binding_decl | {"unexpected": 0},
                             binding_decl | {"sort": binding_decl["sort"] | {"unexpected": 0}}):
                let_node["bindings"][0] = bad_decl
                invalid = cbor_codec.encode_document(document)
                source.write_bytes(invalid)
                with checks.assertRaises(ValueError):
                    model_schema.loads(invalid, binding.root)
                with checks.assertRaises(LeanError):
                    bridge.rewrite_model(str(source), str(target))

        named_and_positional_references()

        @settings(max_examples=50)
        @given(record=cases.values, exponent=st.integers(2, 11), significand=st.integers(2, 53),
               data=st.data())
        def floating_point_construction(record, exponent, significand, data):
            sort = TermSort.fp(exponent, significand)
            widths = (1, exponent, significand - 1)
            sign, exp, fraction = (
                data.draw(term(TermSort.bv(width), (), depth=1)) for width in widths
            )
            tail = TypedExpr("concat", TermSort.bv(exponent + significand - 1), (exp, fraction))
            bits = TypedExpr("concat", TermSort.bv(exponent + significand), (sign, tail))
            check_expression_alias(record, "witness", TypedExpr("fp_construct", sort, (sign, exp, fraction)),
                                   TypedExpr("bv_to_fp", sort, (bits,)))

        floating_point_construction()

        closed_layout = bridge.describe_closed(None)
        closed_binding = model_schema.bind_lean(closed_layout)
        closed = model_cases(closed_layout, closed_binding)

        @settings(max_examples=50)
        @given(record=closed.values)
        def closed_scope(record):
            observe(record, closed_layout, bridge.observe_closed)
            bridge.rewrite_closed(str(source), str(target))
            assert source.read_bytes() == target.read_bytes()
            assert model_schema.load(target, closed_binding.root) == record

        closed_scope()
        for missing in (TypedExpr.at(0, TermSort.bool()), TypedExpr.var("missing", TermSort.bool())):
            with checks.assertRaisesRegex(ValueError, "context|scope|reference"):
                model_schema.dumps(closed_binding.root(guard=missing))
            invalid = cbor_codec.dumps({"guard": missing})
            with checks.assertRaisesRegex(ValueError, "context|scope|reference"):
                model_schema.loads(invalid, closed_binding.root)
            source.write_bytes(invalid)
            with checks.assertRaises(LeanError):
                bridge.rewrite_closed(str(source), str(target))

        value = closed_binding.root(guard=TypedExpr.bool_lit(True))
        canonical = model_schema.dumps(value)
        document = cbor_codec.decode_document(canonical)
        dag = document["expression_dag"]
        dag["nodes"].append({"op": "var", "sort": {"kind": "bool"}, "args": [], "index": 0})
        dag["roots"].append(1)
        invalid = cbor_codec.encode_document(document)
        source.write_bytes(invalid)
        with checks.assertRaisesRegex(ValueError, "declared context"):
            model_schema.loads(invalid, closed_binding.root)
        with checks.assertRaises(LeanError):
            bridge.rewrite_closed(str(source), str(target))

        # The indexed codec preserves detached syntax without interpreting its
        # operators. Both concept readers hydrate only the listed roots.
        dag["roots"].pop()
        dag["nodes"][-1] = {"op": "bool_not", "sort": {"kind": "bool"}, "args": []}
        detached = cbor_codec.encode_document(document)
        source.write_bytes(detached)
        assert cbor_codec.decode_document(detached) == document
        assert model_schema.load(source, closed_binding.root) == value
        bridge.rewrite_closed(str(source), str(target))
        assert target.read_bytes() == canonical

        fixed = model_schema.bind_lean(bridge.describe_fixed(None))
        absent = fixed.root(guard=None)
        canonical = model_schema.dumps(absent)
        document = cbor_codec.decode_document(canonical)
        dag = document["expression_dag"]
        dag["nodes"].append({"op": "var", "sort": {"kind": "bool"}, "args": [], "index": 0})
        dag["roots"].append(0)
        source.write_bytes(cbor_codec.encode_document(document))
        assert model_schema.load(source, fixed.root) == absent
        bridge.rewrite_fixed(str(source), str(target))
        assert target.read_bytes() == canonical

    print(f"{total} Hypothesis round trips through Python and Lean ({len(cases.focused)} schema coverage paths).")
    print(f"{observed} Hypothesis comparisons against independently observed Lean values.")


if __name__ == "__main__":
    main(*argv[1:])
