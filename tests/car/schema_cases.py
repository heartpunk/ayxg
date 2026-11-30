"""Hypothesis properties derived from the live Lean model layout."""

from dataclasses import dataclass, fields, replace
from pathlib import Path
from sys import argv
from tempfile import TemporaryDirectory
from unittest import TestCase

from hypothesis import given, note, settings, strategies as st
from lean_py import LeanError, LeanLibrary

from ayxg import cbor_codec, model_schema
from ayxg.expr import Declaration, TermSort, TypedExpr
from programs import term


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
    ).map(lambda order: tuple(Declaration(f"slot_{i}", sort) for i, sort in enumerate(order)))
    context = st.shared(contexts, key="declarations")
    primitives = {
        "int": st.integers(), "nat": st.integers(min_value=0), "bool": st.booleans(),
        "text": st.text(max_size=40), "bytes": st.binary(max_size=48),
        "float": st.floats(allow_infinity=False, allow_nan=False), "null": st.none(),
        "declaration": st.builds(Declaration, st.text(max_size=16), sorts), "sort": sorts,
    }

    def expressions(item):
        sort = None if item["sort"] is None else TermSort.from_data(item["sort"])

        def from_context(declarations, references_only=False):
            pool = tuple(TypedExpr.at(i, decl.sort) for i, decl in enumerate(declarations))
            if references_only:
                return st.sampled_from([ref for ref in pool if sort is None or ref.sort == sort])
            selected = st.sampled_from(tuple(dict.fromkeys(decl.sort for decl in declarations)))
            return term(sort, pool, depth=2) if sort is not None else selected.flatmap(
                lambda chosen: term(chosen, pool, depth=2)
            )

        return Cases(context.flatmap(from_context), (
            Focus("free-reference", context.flatmap(lambda decls: from_context(decls, True)), True),
        ))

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
            return record(binding.types[item["name"]], item["fields"], item.get("context_field"))
        if kind == "sum":
            arms = {case["tag"]: record(binding.types[f"{item['name']}.{case['tag']}"], case["fields"])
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
    binding = model_schema.bind_lean(layout)
    cases = model_cases(layout, binding)
    checks = TestCase()
    total = 0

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

        @settings(max_examples=200)
        @given(record=cases.values)
        def arbitrary_round_trip(record):
            round_trip(record)

        arbitrary_round_trip()

        for focus in cases.focused:
            @settings(max_examples=30)
            @given(record=focus.values)
            def focused_round_trip(record):
                note(focus.path)
                round_trip(record, invalid_context=focus.reference)

            focused_round_trip()

    print(f"{total} Hypothesis round trips through Python and Lean ({len(cases.focused)} schema coverage paths).")


if __name__ == "__main__":
    main(*argv[1:])
