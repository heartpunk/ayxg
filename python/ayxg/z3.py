"""DAG-preserving conversion between typed QF_ABV expressions and Z3."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from threading import local

import z3

from ayxg.expr import (
    BOOL,
    ArtifactError,
    Declaration,
    TermSort,
    TypedExpr,
    UnsupportedTheoryError,
)

_BINARY = {
    z3.Z3_OP_BADD: "bv_add",
    z3.Z3_OP_BSUB: "bv_sub",
    z3.Z3_OP_BMUL: "bv_mul",
    z3.Z3_OP_BUDIV: "bv_udiv",
    z3.Z3_OP_BSDIV: "bv_sdiv",
    z3.Z3_OP_BUREM: "bv_urem",
    z3.Z3_OP_BSREM: "bv_srem",
    z3.Z3_OP_BAND: "bv_and",
    z3.Z3_OP_BOR: "bv_or",
    z3.Z3_OP_BXOR: "bv_xor",
    z3.Z3_OP_BSHL: "bv_shl",
    z3.Z3_OP_BLSHR: "bv_lshr",
    z3.Z3_OP_BASHR: "bv_ashr",
    z3.Z3_OP_ULT: "bv_ult",
    z3.Z3_OP_ULEQ: "bv_ule",
    z3.Z3_OP_SLT: "bv_slt",
    z3.Z3_OP_SLEQ: "bv_sle",
    z3.Z3_OP_EQ: "eq",
}

_REVERSED_BINARY = {
    z3.Z3_OP_UGT: "bv_ult",
    z3.Z3_OP_UGEQ: "bv_ule",
    z3.Z3_OP_SGT: "bv_slt",
}

_INDEXED_ROTATES = {z3.Z3_OP_ROTATE_LEFT, z3.Z3_OP_ROTATE_RIGHT}
_EXTENDED_ROTATES = {z3.Z3_OP_EXT_ROTATE_LEFT, z3.Z3_OP_EXT_ROTATE_RIGHT}
_LEFT_ROTATES = {z3.Z3_OP_ROTATE_LEFT, z3.Z3_OP_EXT_ROTATE_LEFT}

_ASSOCIATIVE_BV = {
    z3.Z3_OP_BADD,
    z3.Z3_OP_BMUL,
    z3.Z3_OP_BAND,
    z3.Z3_OP_BOR,
    z3.Z3_OP_BXOR,
}

_CONVERSION_LOCAL = local()


@contextmanager
def typed_conversion_cache() -> Iterator[None]:
    """Share pure Z3-node translations across one complete artifact object."""

    existing = getattr(_CONVERSION_LOCAL, "cache", None)
    if existing is not None:
        yield
        return
    _CONVERSION_LOCAL.cache = {}
    try:
        yield
    finally:
        del _CONVERSION_LOCAL.cache


def sort_from_z3(sort: z3.SortRef) -> TermSort:
    if sort.kind() == z3.Z3_BOOL_SORT:
        return BOOL
    if sort.kind() == z3.Z3_BV_SORT:
        return TermSort.bv(sort.size())
    if sort.kind() == z3.Z3_FLOATING_POINT_SORT:
        return TermSort.fp(sort.ebits(), sort.sbits())
    if sort.kind() == z3.Z3_ROUNDING_MODE_SORT:
        return TermSort.rounding_mode()
    if sort.kind() == z3.Z3_ARRAY_SORT:
        domain = sort.domain()
        range_sort = sort.range()
        if (
            domain.kind() != z3.Z3_BV_SORT
            or range_sort.kind() != z3.Z3_BV_SORT
        ):
            raise UnsupportedTheoryError("only BV-indexed BV-valued arrays are admitted")
        return TermSort.array(domain.size(), range_sort.size())
    raise UnsupportedTheoryError(f"unsupported Z3 sort: {sort}")


def sort_to_z3(sort: TermSort, ctx: z3.Context) -> z3.SortRef:
    """Reconstruct one admitted artifact sort in the supplied context."""

    if sort == BOOL:
        return z3.BoolSort(ctx=ctx)
    if sort.kind == "bv":
        return z3.BitVecSort(sort.width, ctx=ctx)
    if sort.kind == "fp":
        return z3.FPSort(sort.exponent_bits, sort.significand_bits, ctx=ctx)
    if sort.kind == "rm":
        return z3.RNE(ctx=ctx).sort()
    if sort.kind == "array":
        return z3.ArraySort(
            z3.BitVecSort(sort.index_width, ctx=ctx),
            z3.BitVecSort(sort.value_width, ctx=ctx),
        )
    raise ArtifactError(f"unsupported artifact sort: {sort.kind!r}")


def declaration_variables(
    declarations: tuple[Declaration, ...],
    ctx: z3.Context,
) -> dict[str, z3.ExprRef]:
    """Create one shared Z3 variable environment for semantic comparison."""

    result: dict[str, z3.ExprRef] = {}
    for declaration in declarations:
        sort = sort_to_z3(declaration.sort, ctx)
        result[declaration.name] = z3.Const(declaration.name, sort)
    return result


def expr_to_z3(
    expression: TypedExpr,
    variables: Mapping[str, z3.ExprRef] | Sequence[tuple[str, z3.ExprRef]],
    ctx: z3.Context,
    *,
    memo: dict[object, tuple[TypedExpr, z3.ExprRef]] | None = None,
) -> z3.ExprRef:
    """Interpret one typed expression in a fixed Z3 environment."""

    from ._scoped import interpret
    def apply(node: TypedExpr, args: tuple[z3.ExprRef, ...]) -> z3.ExprRef:
        if node.op == "bool_lit":
            return z3.BoolVal(node.value, ctx=ctx)
        if node.op == "rm_lit":
            from .fp_z3 import rounding_mode_to_z3
            return rounding_mode_to_z3(node.value, ctx)
        if node.op == "bv_lit":
            return z3.BitVecVal(node.value, node.sort.width, ctx=ctx)
        if node.op.startswith("fp_") or node.op in {"bv_to_fp", "sbv_to_fp", "ubv_to_fp"}:
            from .fp_z3 import fp_node_to_z3
            result = fp_node_to_z3(node, args, ctx)
        elif node.op == "const_array":
            result = z3.K(sort_to_z3(node.sort, ctx).domain(), args[0])
        elif node.op == "bool_not":
            result = z3.Not(args[0])
        elif node.op == "bv_not":
            result = ~args[0]
        elif node.op == "bool_and":
            result = z3.And(args[0], args[1])
        elif node.op == "bool_or":
            result = z3.Or(args[0], args[1])
        elif node.op == "bv_add":
            result = args[0] + args[1]
        elif node.op == "bv_sub":
            result = args[0] - args[1]
        elif node.op == "bv_mul":
            result = args[0] * args[1]
        elif node.op == "bv_udiv":
            result = z3.UDiv(args[0], args[1])
        elif node.op == "bv_sdiv":
            result = args[0] / args[1]
        elif node.op == "bv_urem":
            result = z3.URem(args[0], args[1])
        elif node.op == "bv_srem":
            result = z3.SRem(args[0], args[1])
        elif node.op == "bv_and":
            result = args[0] & args[1]
        elif node.op == "bv_or":
            result = args[0] | args[1]
        elif node.op == "bv_xor":
            result = args[0] ^ args[1]
        elif node.op == "bv_shl":
            result = args[0] << args[1]
        elif node.op == "bv_lshr":
            result = z3.LShR(args[0], args[1])
        elif node.op == "bv_ashr":
            result = args[0] >> args[1]
        elif node.op == "bv_ult":
            result = z3.ULT(args[0], args[1])
        elif node.op == "bv_ule":
            result = z3.ULE(args[0], args[1])
        elif node.op == "bv_slt":
            result = args[0] < args[1]
        elif node.op == "bv_sle":
            result = args[0] <= args[1]
        elif node.op == "eq":
            result = args[0] == args[1]
        elif node.op == "ite":
            result = z3.If(args[0], args[1], args[2])
        elif node.op == "zero_extend":
            result = z3.ZeroExt(node.amount, args[0])
        elif node.op == "sign_extend":
            result = z3.SignExt(node.amount, args[0])
        elif node.op == "extract":
            result = z3.Extract(node.hi, node.lo, args[0])
        elif node.op == "concat":
            result = z3.Concat(args[0], args[1])
        elif node.op == "select":
            result = z3.Select(args[0], args[1])
        elif node.op == "store":
            result = z3.Store(args[0], args[1], args[2])
        else:
            raise ArtifactError(
                f"unsupported typed expression operator: {node.op!r}"
            )
        return result
    environment = tuple(variables.items()) if isinstance(variables, Mapping) else tuple(variables)
    from .expr import Declaration
    from .qfabv import QFAbvContext
    try:
        QFAbvContext(tuple(Declaration(name, sort_from_z3(value.sort())) for name, value in environment)).check_expression(expression)
    except ValueError as error:
        raise ArtifactError(str(error)) from error
    if any(value.ctx != ctx for _, value in environment):
        raise ArtifactError("Z3 environment belongs to another context")
    cache_scope = (ctx.ref().value, tuple((name, value.get_id()) for name, value in environment))
    result, = interpret((expression,), environment, apply, root_memo=memo, cache_scope=cache_scope)
    return result

def _fold(op: str, args: tuple[TypedExpr, ...], identity: bool) -> TypedExpr:
    if not args:
        return TypedExpr.bool_lit(identity)
    result = args[0]
    for arg in args[1:]:
        result = TypedExpr.binary(op, result, arg)
    return result


def _rotate_at_split(value: TypedExpr, width: int, split: int) -> TypedExpr:
    if split == 0:
        return value
    return TypedExpr.concat_all((
        TypedExpr.extract(value, split - 1, 0),
        TypedExpr.extract(value, width - 1, split),
    ))


def _lower_bv_rotate(value: TypedExpr, count: int | TypedExpr, *, left: bool) -> TypedExpr:
    width = value.sort.require_bv_width()
    if width == 1:
        return value
    if isinstance(count, TypedExpr) and count.op == "bv_lit":
        assert type(count.value) is int
        count = count.value
    direction = -1 if left else 1
    if isinstance(count, int):
        return _rotate_at_split(value, width, direction * count % width)

    # Split once so re-export does not put extracts above nested word-sized ITEs.
    bits = tuple(TypedExpr.extract(value, index, index) for index in range(width))
    one = TypedExpr.bv_lit(1, 1)
    split = direction % width
    # Count bit i contributes a rotation by 2**i modulo the operand width.
    for index in range(width):
        if split == 0:
            break
        enabled = TypedExpr.equal(TypedExpr.extract(count, index, index), one)
        bits = tuple(
            TypedExpr.ite(enabled, bits[(position + split) % width], previous)
            for position, previous in enumerate(bits)
        )
        split = 2 * split % width
    return TypedExpr.concat_all(reversed(bits))


def expr_from_z3(expression: z3.ExprRef) -> TypedExpr:
    """Translate exactly the admitted ordinary QF_ABV surface."""

    cache = getattr(_CONVERSION_LOCAL, "cache", None)
    if cache is None:
        with typed_conversion_cache():
            return expr_from_z3(expression)
    key = (expression.ctx_ref().value, expression.get_id())
    cached = cache.get(key)
    if cached is not None:
        return cached[1]
    result = _expr_from_z3_uncached(expression)
    cache[key] = (expression, result)
    return result


def _expr_from_z3_uncached(expression: z3.ExprRef) -> TypedExpr:
    """Translate one node while `expr_from_z3` owns DAG memoization."""

    if not isinstance(expression, z3.ExprRef):
        raise ArtifactError("typed Z3 input must be an expression")
    sort = sort_from_z3(expression.sort())
    if z3.is_true(expression):
        return TypedExpr.bool_lit(True)
    if z3.is_false(expression):
        return TypedExpr.bool_lit(False)
    if z3.is_bv_value(expression):
        return TypedExpr.bv_lit(expression.size(), expression.as_long())

    kind = expression.decl().kind()
    from .fp_z3 import FP_Z3_OPERATORS, fp_leaf_from_z3
    leaf = fp_leaf_from_z3(expression, sort)
    if leaf is not None:
        return leaf
    raw_children = tuple(expression.children())
    if kind in {z3.Z3_OP_AND, z3.Z3_OP_OR}:
        raw_children = tuple(sorted(raw_children, key=lambda child: child.sexpr()))
    children = tuple(expr_from_z3(child) for child in raw_children)
    if kind in FP_Z3_OPERATORS:
        op = FP_Z3_OPERATORS[kind]
        if kind == z3.Z3_OP_FPA_TO_FP:
            op = "bv_to_fp" if len(children) == 1 else ("fp_to_fp" if children[1].sort.kind == "fp" else "sbv_to_fp")
        return TypedExpr(op, sort, children)
    if kind == z3.Z3_OP_UNINTERPRETED and not children:
        return TypedExpr.var(str(expression.decl().name()), sort)
    if kind == z3.Z3_OP_NOT:
        return TypedExpr.unary("bool_not", children[0])
    if kind == z3.Z3_OP_AND:
        return _fold("bool_and", children, True)
    if kind == z3.Z3_OP_OR:
        return _fold("bool_or", children, False)
    if kind == z3.Z3_OP_ITE:
        return TypedExpr.ite(children[0], children[1], children[2])
    if kind in _INDEXED_ROTATES:
        count, = expression.params()
        # Z3 takes an unsigned index but reads it back as a signed C int.
        return _lower_bv_rotate(children[0], count & 0xffff_ffff, left=kind in _LEFT_ROTATES)
    if kind in _EXTENDED_ROTATES:
        return _lower_bv_rotate(children[0], children[1], left=kind in _LEFT_ROTATES)
    if kind in _BINARY:
        if kind == z3.Z3_OP_EQ and len(children) >= 2:
            return _fold(
                "bool_and",
                tuple(
                    TypedExpr.binary("eq", children[0], child)
                    for child in children[1:]
                ),
                True,
            )
        if kind in _ASSOCIATIVE_BV and len(children) >= 2:
            result = children[0]
            for child in children[1:]:
                result = TypedExpr.binary(_BINARY[kind], result, child)
            return result
        if len(children) != 2:
            raise ArtifactError(
                f"Z3 operator {expression.decl().name()} ({kind}) has "
                f"arity {len(children)}; expected 2"
            )
        return TypedExpr.binary(_BINARY[kind], children[0], children[1])
    if kind in _REVERSED_BINARY:
        if len(children) != 2:
            raise ArtifactError(
                f"Z3 operator {expression.decl().name()} ({kind}) has "
                f"arity {len(children)}; expected 2"
            )
        return TypedExpr.binary(
            _REVERSED_BINARY[kind],
            children[1],
            children[0],
        )
    if kind == z3.Z3_OP_DISTINCT:
        if len(children) != 2:
            raise ArtifactError("only binary distinct is admitted")
        return TypedExpr.unary(
            "bool_not",
            TypedExpr.binary("eq", children[0], children[1]),
        )
    if kind == z3.Z3_OP_BNOT:
        if len(children) != 1:
            raise ArtifactError("bit-vector not must have one operand")
        return TypedExpr.unary("bv_not", children[0])
    if kind in {z3.Z3_OP_ZERO_EXT, z3.Z3_OP_SIGN_EXT}:
        params = expression.params()
        if len(params) != 1 or type(params[0]) is not int:
            raise ArtifactError("Z3 extension has malformed parameters")
        return TypedExpr(
            "zero_extend" if kind == z3.Z3_OP_ZERO_EXT else "sign_extend",
            sort,
            children,
            amount=params[0],
        )
    if kind == z3.Z3_OP_EXTRACT:
        params = expression.params()
        if (
            len(params) != 2
            or type(params[0]) is not int
            or type(params[1]) is not int
        ):
            raise ArtifactError("Z3 extract has malformed parameters")
        return TypedExpr(
            "extract",
            sort,
            children,
            hi=params[0],
            lo=params[1],
        )
    if kind == z3.Z3_OP_CONCAT:
        if len(children) < 2:
            raise ArtifactError("Z3 concat must have at least two operands")
        result = children[0]
        for child in children[1:]:
            result = TypedExpr(
                "concat",
                TermSort.bv(result.sort.width + child.sort.width),
                (result, child),
            )
        return result
    if kind == z3.Z3_OP_CONST_ARRAY:
        return TypedExpr("const_array", sort, children)
    if kind == z3.Z3_OP_SELECT:
        return TypedExpr("select", sort, children)
    if kind == z3.Z3_OP_STORE:
        return TypedExpr("store", sort, children)
    raise UnsupportedTheoryError(
        f"unsupported Z3 operator {expression.decl().name()} ({kind})"
    )

