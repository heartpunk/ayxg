"""Compare array equality through the Bazel-built Lean runner, Python, and Z3."""
import argparse
import json
from pathlib import Path
import random
import z3
from ayxg.expr import Declaration, TermSort, TypedExpr
from ayxg.qfabv import ArraySort, QFAbvArrayValue
from ayxg.eval import _eval_nodes
from ayxg.z3 import expr_to_z3, expr_from_z3
from differential_expr import LeanOracle, test_artifacts

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bridge-runner", type=Path, required=True)
    parser.add_argument("--artifacts", type=Path, default=test_artifacts(".array-equality"))
    args = parser.parse_args()
    args.artifacts.mkdir(parents=True, exist_ok=True)
    rng = random.Random(20261002)
    requests, expected, solver_failures = [], [], []
    for i in range(300):
        iw, vw = rng.randint(1, 4), rng.choice([1, 3, 8, 32])
        sort = ArraySort(iw, vw)
        values = [rng.randrange(1 << vw) for _ in range(1 << iw)]
        other = values.copy()
        if i % 3 == 1:
            j = rng.randrange(len(other)); other[j] ^= 1
        defaults = [rng.randrange(1 << vw), rng.randrange(1 << vw)]
        arrays = [QFAbvArrayValue(sort, d, tuple((j, v) for j, v in enumerate(vs) if v != d))
                  for d, vs in zip(defaults, [values, other])]
        declarations = [Declaration(n, sort.encode()) for n in ["a", "b"]]
        expr = TypedExpr.equal(*(TypedExpr.var(d.name, d.sort) for d in declarations))
        if i % 3 == 2:
            expr = TypedExpr.negate(expr)
        py = _eval_nodes((expr,), dict(zip(["a", "b"], arrays)))[0]
        variables = {}
        for name, arr in zip(["a", "b"], arrays):
            term = z3.K(z3.BitVecSort(iw), z3.BitVecVal(arr.default, vw))
            for key, value in arr.entries:
                term = z3.Store(term, z3.BitVecVal(key, iw), z3.BitVecVal(value, vw))
            variables[name] = term
        smt = expr_to_z3(expr, variables, z3.main_ctx())
        solver = z3.Solver(); solver.add(smt != z3.BoolVal(py))
        result = solver.check()
        if result != z3.unsat:
            solver_failures.append({"case": i, "sort": [iw, vw], "python": py,
                "result": str(result), "reason": solver.reason_unknown(), "expression": smt.sexpr()})
        # Reverse conversion admits both equality and disequality of arrays.
        expr_from_z3(smt)
        requests.append({"declarations": [d.to_data() for d in declarations],
            "values": [{"default": a.default, "entries": list(a.entries)} for a in arrays],
            "expression": expr.to_data()})
        expected.append(py)
    oracle = LeanOracle(args.bridge_runner, args.artifacts)
    try:
        actual = [oracle.evaluate(request)["value"] for request in requests]
    finally:
        oracle.close()
    assert actual == expected, (actual, expected)
    print(f"300 array equality/disequality cases: Lean = Python; Z3 discrepancies: {len(solver_failures)}")
    if solver_failures:
        report = args.artifacts / "z3-discrepancies.json"
        report.parent.mkdir(parents=True, exist_ok=True)
        report.write_text(json.dumps({"version": z3.get_version_string(), "failures": solver_failures}, indent=2) + "\n")
    assert not solver_failures, "Z3 discrepancies retained; validation FAILED"


if __name__ == "__main__":
    main()
