#!/usr/bin/env python3
"""Benchmark exact solvers on the no-three-in-line problem (finding 2n points).

Each solver gets the same model: a boolean per grid point, exactly two points
in every row and every column, and at most two on every line through three
or more grid points. A solver's answer is only a candidate: every returned
set is rechecked here by `check` (exact integer orientation tests over all
triples), independently of the solver. A solver that proves the model
infeasible would prove D(n) < 2n only if the model is right; no such claim
is made from this script.

Usage: no3_bench.py SOLVER N TIMEOUT [SYM]   (SOLVER in sat, cpsat, ilp;
SYM in none, rot2, rot4, for sat only: solutions invariant under the half or
quarter turn, one variable per orbit)
"""
import itertools
import json
import sys
import time
from math import gcd


def grid_lines(n):
    """The lines through at least three points of the n x n grid, as lists of
    points (each line once)."""
    lines = {}
    pts = [(x, y) for x in range(n) for y in range(n)]
    for (x1, y1), (x2, y2) in itertools.combinations(pts, 2):
        a, b = y2 - y1, x1 - x2
        g = gcd(a, b)
        a, b = a // g, b // g
        if a < 0 or (a == 0 and b < 0):
            a, b = -a, -b
        c = a * x1 + b * y1
        lines.setdefault((a, b, c), set()).update([(x1, y1), (x2, y2)])
    return [(key, sorted(s)) for key, s in lines.items() if len(s) >= 3]


def is_axis(key):
    """Rows and columns, which the model constrains to exactly two points."""
    a, b, _ = key
    return a == 0 or b == 0


def check(n, sol):
    """Exact check: distinct points of the grid, no three collinear."""
    assert len(set(sol)) == len(sol)
    assert all(0 <= x < n and 0 <= y < n for x, y in sol)
    for (x1, y1), (x2, y2), (x3, y3) in itertools.combinations(sol, 3):
        if (x2 - x1) * (y3 - y1) == (x3 - x1) * (y2 - y1):
            return False
    return True


SYM = "none"


def orbit_rep(n, p):
    """The representative of p's orbit under the symmetry SYM: rot4 (quarter
    turns about the centre), rot2 (half turn) or none."""
    x, y = p
    if SYM == "none":
        return p
    orb = [(x, y), (n - 1 - x, n - 1 - y)]
    if SYM == "rot4":
        orb += [(n - 1 - y, x), (y, n - 1 - x)]
    return min(orb)


def solve_sat(n, lines, timeout):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool
    from pysat.solvers import Solver
    pool = IDPool()
    # one variable per orbit; a line meeting an orbit twice counts it twice
    v = {(x, y): pool.id(orbit_rep(n, (x, y))) for x in range(n) for y in range(n)}
    cnf = CNF()
    for i in range(n):
        for group in ([v[(i, y)] for y in range(n)], [v[(x, i)] for x in range(n)]):
            cnf.extend(CardEnc.equals(group, 2, vpool=pool, encoding=EncType.seqcounter).clauses)
    seen = set()
    for key, L in lines:
        if is_axis(key):  # rows and columns are already exact
            continue
        lits = tuple(sorted(v[p] for p in L))
        if lits in seen:  # the image of a line under the symmetry
            continue
        seen.add(lits)
        cnf.extend(CardEnc.atmost(list(lits), 2, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    import threading
    with Solver(name="cadical153", bootstrap_with=cnf.clauses) as s:
        timer = threading.Timer(timeout, s.interrupt)
        timer.start()
        ok = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        if ok:
            m = set(l for l in s.get_model() if l > 0)
            return [p for p, i in v.items() if i in m], "sat"
        return None, "unsat" if ok is False else "timeout"


def solve_cpsat(n, lines, timeout):
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    v = {(x, y): m.NewBoolVar(f"v{x}_{y}") for x in range(n) for y in range(n)}
    for i in range(n):
        m.Add(sum(v[(i, y)] for y in range(n)) == 2)
        m.Add(sum(v[(x, i)] for x in range(n)) == 2)
    for key, L in lines:
        if not is_axis(key):
            m.Add(sum(v[p] for p in L) <= 2)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    r = s.Solve(m)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [p for p in v if s.Value(v[p])], "sat"
    return None, "unsat" if r == cp_model.INFEASIBLE else "timeout"


def solve_ilp(n, lines, timeout):
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    idx = {(x, y): x * n + y for x in range(n) for y in range(n)}
    rows = [[(i, y) for y in range(n)] for i in range(n)] + [[(x, i) for x in range(n)] for i in range(n)]
    others = [L for key, L in lines if not is_axis(key)]
    A = lil_matrix((len(rows) + len(others), n * n))
    for r, L in enumerate(rows + others):
        for p in L:
            A[r, idx[p]] = 1
    lb = np.r_[np.full(len(rows), 2), np.zeros(len(others))]
    ub = np.r_[np.full(len(rows), 2), np.full(len(others), 2)]
    res = milp(np.zeros(n * n), constraints=LinearConstraint(A.tocsr(), lb, ub),
               integrality=np.ones(n * n), bounds=Bounds(0, 1),
               options={"time_limit": timeout, "disp": False})
    if res.x is not None and res.status in (0, 1) and res.success:
        return [p for p, i in idx.items() if res.x[i] > 0.5], "sat"
    if res.status == 2:
        return None, "unsat"
    return None, "timeout"


def main():
    global SYM
    solver, n, timeout = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    if len(sys.argv) > 4:
        SYM = sys.argv[4]
    t0 = time.time()
    lines = grid_lines(n)
    t1 = time.time()
    sol, status = {"sat": solve_sat, "cpsat": solve_cpsat, "ilp": solve_ilp}[solver](n, lines, timeout)
    t2 = time.time()
    ok = check(n, sol) if sol else None
    print(json.dumps({"solver": solver, "sym": SYM, "n": n, "lines": len(lines), "status": status,
                      "points": len(sol) if sol else 0, "exact_check": ok,
                      "model_seconds": round(t1 - t0, 2), "solve_seconds": round(t2 - t1, 2),
                      "solution": sorted(sol) if sol else None}))


if __name__ == "__main__":
    main()
