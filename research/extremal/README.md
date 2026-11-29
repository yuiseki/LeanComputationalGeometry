# Searches for extremal configurations

Unverified search code for the Leaps in Bounds targets in
[`docs/LEAPS_IN_BOUNDS.md`](../../docs/LEAPS_IN_BOUNDS.md). A search result is
only a candidate: it becomes a bound when an exact checker accepts it (the
Python checkers of Leaps in Bounds, or the Lean-verified checkers in its
`formal/LeapsInBounds/Proofs/`).

- `heilbronn_search.py`: Heilbronn configurations in the square or the
  triangle. Sequential linear programming on the epigraph form with a trust
  region (converges to KKT points, not global optima), with random starts,
  perturbed records, basin hopping (`--hop`) and a soft-min continuation
  (`--soft`); the best point is snapped to rationals and its least area
  computed exactly.
- `run_batch.sh`: the batch of random and perturbed-record runs.
- `heilbronn_records_2026-11-29.json`: the certified record configurations
  for `n = 3..36`, extracted from the Leaps in Bounds certificates.
- `no3_bench.py`: the no-three-in-line model (two points per row and column,
  at most two per line) for CaDiCaL (`sat`), CP-SAT and HiGHS (`ilp`), with
  optional half-turn or quarter-turn symmetry for SAT. Every returned set is
  rechecked by exact orientation tests over all triples.

Dependencies: numpy, scipy, mpmath; `python-sat` and `ortools` for
`no3_bench.py`.
