"""Shrinking strategies for small, well-sorted guarded transition systems."""

from hypothesis import strategies as st

from ayxg import ArraySort, QFAbvArrayValue
from ayxg.expr import TermSort, TypedExpr


BOOL = TermSort.bool()
PC = TermSort.bv(64)
MEM = TermSort.array(3, 8)
SORTS = [BOOL, TermSort.bv(1), TermSort.bv(8), PC, TermSort.bv(129), MEM]


@st.composite
def term(draw, sort, pool, depth):
    """Use only operands of the required sort; reuse or extend the current DAG."""
    choices = ["leaf"]
    if depth:
        choices += ["ite"]
        if sort == BOOL:
            choices += ["bool_not", "bool_and", "bool_or", "eq", "bv_ult"]
        elif sort.kind == "bv":
            choices += ["bv_not", "bv_add", "bv_sub", "bv_xor", "bv_and"]
            if sort == TermSort.bv(8) and any(x.sort == MEM for x in pool):
                choices += ["select"]
        else:
            choices += ["store"]
    operation = draw(st.sampled_from(choices))

    def child(wanted):
        return draw(term(wanted, pool, depth - 1))

    if operation == "leaf":
        available = [x for x in pool if x.sort == sort]
        if available and (sort == MEM or draw(st.booleans())):
            return draw(st.sampled_from(available))
        if sort == BOOL:
            return TypedExpr.bool_lit(draw(st.booleans()))
        return TypedExpr.bv_lit(sort.width, draw(st.integers(0, 2**sort.width - 1)))
    if operation == "ite":
        return TypedExpr.ite(child(BOOL), child(sort), child(sort))
    if operation in ("bool_not", "bv_not"):
        return TypedExpr.unary(operation, child(sort))
    if operation == "select":
        return TypedExpr.select(child(MEM), child(TermSort.bv(3)))
    if operation == "store":
        return TypedExpr("store", MEM, (child(MEM), child(TermSort.bv(3)), child(TermSort.bv(8))))
    operand_sort = sort
    if operation in ("eq", "bv_ult"):
        operand_sort = draw(st.sampled_from([TermSort.bv(1), TermSort.bv(8), PC, TermSort.bv(129)]))
    return TypedExpr.binary(operation, child(operand_sort), child(operand_sort))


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
            gaps.append({"static_occurrence_id": site,
                         "reason": draw(st.sampled_from(["unsupported", "unresolved"]))})
            continue
        statuses = draw(st.lists(st.sampled_from(["address", "symbolic", "error"]), min_size=1, max_size=3))
        at_site = TypedExpr.binary("eq", rip, TypedExpr.bv_lit(64, site))
        for i, status in enumerate(statuses):
            guard = TypedExpr.binary("bool_and", at_site, draw(term(BOOL, pool, depth=2)))
            edge = {"source": site, "edge_id": {"static_occurrence_id": site, "outcome_id": i}}
            target = {"kind": status}
            updates = []
            if status == "error":
                pc = rip
                edge.update(draw(st.sampled_from([
                    {"jumpkind": "Ijk_SigILL", "fault_kind": "invalid_opcode"},
                    {"jumpkind": "Ijk_SigFPE_IntDiv", "fault_kind": "integer_division"},
                ])))
            else:
                if status == "address":
                    target["value"] = draw(st.sampled_from(sites))
                    pc = TypedExpr.bv_lit(64, target["value"])
                else:
                    pc = target["value"] = draw(term(PC, pool, depth=2))
                updates.append({"name": "rip", "value": pc})
                for name, sort in declarations[1:]:
                    if draw(st.booleans()):
                        rhs = draw(term(sort, pool, depth=2))
                        updates.append({"name": name, "value": rhs})
                        pool.append(rhs)
            edge["summary"] = {"guard": guard, "target": target, "mirrored_pc": pc,
                               "simultaneous_update": updates}
            edges.append(edge)

    def initial(sort):
        if sort == BOOL:
            return draw(st.booleans())
        if sort == MEM:
            return QFAbvArrayValue(ArraySort(3, 8), draw(st.integers(0, 255)))
        return draw(st.integers(0, 2**sort.width - 1))

    values = tuple(initial(sort) for sort in extra)
    doc = {"declarations": [{"name": name, "sort": sort.to_data()} for name, sort in declarations],
           "occurrences": [{"static_occurrence_id": site} for site in sites],
           "local_edges": edges, "unmodeled": gaps}
    return doc, [(pc, *values) for pc in [*sites, 32]]
