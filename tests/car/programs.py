"""Typed fixtures and shrinking strategies for guarded transition systems."""

from dataclasses import dataclass, field
from typing import Annotated, Literal

from hypothesis import strategies as st

from ayxg import ArraySort, QFAbvArrayValue
from ayxg.expr import Declaration, TermSort, TypedExpr
from ayxg.fp import RoundingMode, fp_bits, rm_literal


BOOL = TermSort.bool()
PC = TermSort.bv(64)
MEM = TermSort.array(3, 8)
SORTS = [BOOL, TermSort.bv(1), TermSort.bv(8), PC, TermSort.bv(129), MEM]


@dataclass(frozen=True)
class Occurrence:
    static_occurrence_id: int


@dataclass(frozen=True)
class EdgeId:
    static_occurrence_id: int
    outcome_id: int


@dataclass(frozen=True)
class Assignment:
    name: str
    value: TypedExpr


@dataclass(frozen=True)
class Direct:
    value: int
    kind: Literal["address"] = field(init=False, default="address")


@dataclass(frozen=True)
class Symbolic:
    value: Annotated[TypedExpr, PC]
    kind: Literal["symbolic"] = field(init=False, default="symbolic")


@dataclass(frozen=True)
class Error:
    kind: Literal["error"] = field(init=False, default="error")


@dataclass(frozen=True)
class Summary:
    guard: Annotated[TypedExpr, BOOL]
    target: Direct | Symbolic | Error
    mirrored_pc: Annotated[TypedExpr, PC]
    simultaneous_update: tuple[Assignment, ...]


@dataclass(frozen=True)
class Edge:
    source: int
    edge_id: EdgeId
    summary: Summary
    jumpkind: str | None = None
    fault_kind: str | None = None


@dataclass(frozen=True)
class Gap:
    static_occurrence_id: int
    reason: str


@dataclass(frozen=True)
class Program:
    declarations: tuple[Declaration, ...]
    occurrences: tuple[Occurrence, ...]
    local_edges: tuple[Edge, ...]
    unmodeled: tuple[Gap, ...]


@st.composite
def term(draw, sort, pool, depth):
    """Generate a well-sorted expression with literals and reusable DAG nodes."""
    available = tuple(node for node in pool if node.sort == sort)
    choices = ["literal"]
    if available:
        choices.append("reuse")
    if depth:
        choices.append("ite")
        if sort == BOOL:
            choices += ["bool_not", "bool_and", "bool_or", "eq", "bv_ult"]
        elif sort.kind == "bv":
            choices += ["bv_not", "bv_add", "bv_sub", "bv_xor", "bv_and"]
            arrays = tuple({node.sort: None for node in pool
                            if node.sort.kind == "array" and node.sort.value_width == sort.width})
            if arrays:
                choices.append("select")
        elif sort.kind == "array":
            choices.append("store")
        elif sort.kind == "fp":
            choices += ["fp_abs", "fp_neg"]
    operation = draw(st.sampled_from(choices))

    def child(wanted):
        return draw(term(wanted, pool, depth - 1))

    if operation == "reuse":
        return draw(st.sampled_from(available))
    if operation == "literal":
        if sort == BOOL:
            return TypedExpr.bool_lit(draw(st.booleans()))
        if sort.kind == "rm":
            return rm_literal(draw(st.sampled_from(tuple(RoundingMode))))
        if sort.kind == "fp":
            return fp_bits(sort, draw(st.integers(0, 2**sum(sort.require_fp_widths()) - 1)))
        width = sort.value_width if sort.kind == "array" else sort.width
        value = TypedExpr.bv_lit(width, draw(st.integers(0, 2**width - 1)))
        return TypedExpr("const_array", sort, (value,)) if sort.kind == "array" else value
    if operation == "ite":
        return TypedExpr.ite(child(BOOL), child(sort), child(sort))
    if operation in ("bool_not", "bv_not", "fp_abs", "fp_neg"):
        return TypedExpr.unary(operation, child(sort))
    if operation == "select":
        array = draw(st.sampled_from(arrays))
        return TypedExpr.select(child(array), child(TermSort.bv(array.index_width)))
    if operation == "store":
        index, value = map(TermSort.bv, sort.require_array_widths())
        return TypedExpr("store", sort, (child(sort), child(index), child(value)))
    operand_sort = sort
    if operation in ("eq", "bv_ult"):
        operand_sort = draw(st.sampled_from([TermSort.bv(1), TermSort.bv(8), PC, TermSort.bv(129)]))
    left = child(operand_sort)
    right = left if draw(st.booleans()) else child(operand_sort)
    return TypedExpr.binary(operation, left, right)


@st.composite
def programs(draw):
    extra = draw(st.lists(st.sampled_from(SORTS), max_size=3))
    declarations = [("rip", PC), *((f"r{i}", s) for i, s in enumerate(extra))]
    pool = [TypedExpr.var(name, s) for name, s in declarations]
    rip = pool[0]
    for sort in draw(st.lists(st.sampled_from([s for _, s in declarations]), max_size=3)):
        pool.append(draw(term(sort, pool, depth=2)))

    sites = draw(st.lists(st.integers(0, 31), min_size=1, max_size=3, unique=True).map(sorted))
    edges, gaps = [], []
    for site in sites:
        if draw(st.booleans()):
            gaps.append(Gap(site, draw(st.sampled_from(["unsupported", "unresolved"]))))
            continue
        statuses = draw(st.lists(st.sampled_from(["address", "symbolic", "error"]), min_size=1, max_size=3))
        at_site = TypedExpr.binary("eq", rip, TypedExpr.bv_lit(64, site))
        for i, status in enumerate(statuses):
            guard = TypedExpr.binary("bool_and", at_site, draw(term(BOOL, pool, depth=2)))
            updates = []
            jumpkind = fault_kind = None
            if status == "error":
                pc = rip
                target = Error()
                jumpkind, fault_kind = draw(st.sampled_from([
                    ("Ijk_SigILL", "invalid_opcode"), ("Ijk_SigFPE_IntDiv", "integer_division"),
                ]))
            else:
                if status == "address":
                    target = Direct(draw(st.sampled_from(sites)))
                    pc = TypedExpr.bv_lit(64, target.value)
                else:
                    pc = draw(term(PC, pool, depth=2))
                    target = Symbolic(pc)
                updates.append(Assignment("rip", pc))
                for name, sort in declarations[1:]:
                    if draw(st.booleans()):
                        rhs = draw(term(sort, pool, depth=2))
                        updates.append(Assignment(name, rhs))
                        pool.append(rhs)
            edges.append(Edge(site, EdgeId(site, i), Summary(guard, target, pc, tuple(updates)), jumpkind, fault_kind))

    def initial(sort):
        if sort == BOOL:
            return draw(st.booleans())
        if sort == MEM:
            return QFAbvArrayValue(ArraySort(3, 8), draw(st.integers(0, 255)))
        return draw(st.integers(0, 2**sort.width - 1))

    values = tuple(initial(sort) for sort in extra)
    model = Program(tuple(Declaration(name, sort) for name, sort in declarations),
                    tuple(Occurrence(site) for site in sites), tuple(edges), tuple(gaps))
    return model, [(pc, *values) for pc in [*sites, 32]]
