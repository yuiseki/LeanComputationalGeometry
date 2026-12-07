# Research ledger: Leaps in Bounds targets

Constants tracked by [Leaps in Bounds](https://leapsinbounds.org) that this
library's geometry bears on, what is verified, and where the gaps are. The
proofs that certify bounds live in the Leaps in Bounds fork
(`yuiseki/leaps-in-bounds`, `formal/LeapsInBounds/Proofs/`), because a
certificate must be a theorem of that project, which pins Lean and Mathlib
v4.35.0 and accepts only Mathlib and its own trusted statements as imports.
This library can't be imported there (although it now pins the same
v4.35.0), so the few formulas needed
(the orientation determinant, the triangle area) are restated there and
bridged back here in `LeanComputationalGeometry/Extremal.lean`.

Search code and its raw results are in `research/extremal/`. Nothing found
by a search is a bound until an exact checker accepts it.

Data as of 2026-11-29: `open_targets.json` and `unverified_bounds.json` from
leapsinbounds.org, upstream commit `819c422`.

## What this library's results contribute

| Result here | Use for these targets | Status |
| --- | --- | --- |
| `orient`, `orientI`, exact rational predicates | the Heilbronn area and the crossing criterion are the same determinant; the Leaps proofs restate it (`D`, `idet`, `det2`) because they can't import this library | bridged by `heilbronnArea_eq_orient` |
| collinearity, segment crossing (`properlyIntersect_iff_crossTestI`) | the crossing criterion; Leaps' `crossing_iff` proves the closed-segment version against its own statement | same mathematics, proved again there |
| Simulation of Simplicity (`orientSoS`) | would make general position automatic in a search; the certified objects must be in true general position, so it is not used in any certificate | not used |
| convex hull, extreme points | needed for the even-`n` Heilbronn bound (convex position case) and `Δ(n) ≤ 1/(n - 2)` | not yet usable there (toolchain) |
| ear clipping, triangulation certificates | the `n - 2` triangles of a triangulation are the core of `1/(n - 2)` bounds | not yet usable there |
| Voronoi–Delaunay duality, exact Voronoi cells | a covering certificate for disk covering that stays exact at tight points (cells inside their disks) | idea only |
| half-plane clipping, convex polygon intersection | the regions of a branch and bound over configurations | idea only |
| `orient3d`, 3-D predicates, sphere, gnomonic reduction | kissing numbers and Tammes-type problems live on the sphere; the gnomonic reduction turns spherical caps into planar regions | not used here (Tammes is handled in LeanGeodesy and left untouched) |

## Status of evidence

| Kind | Meaning here |
| --- | --- |
| Lean, verified | a theorem whose type is the trusted statement, passing `scripts/verify_certificates.py --dry-run` (kernel replay, standard axioms only) |
| Witness | an explicit configuration accepted by the family's Python checker in exact arithmetic |
| Numerical | floating point; never a bound |

## Heilbronn triangle problem: `heilbronn-square-{n}`, `heilbronn-triangle-{n}`, n = 3..36

- Definition (trusted, `Statements/Heilbronn.lean`): `H(n)` is the largest
  least area of a triangle on `n` points of `[0, 1]²`; `Δ(n)` the same in the
  triangle `(0,0), (1,0), (0,1)` as a fraction of its area `1/2`. Points may
  coincide; the area is `|det| / 2`, the same formula as `orient` here
  (`heilbronnArea_eq_orient`).
- Lower bounds: all 68 certified as witnesses from Stead's tables before this
  work. Rechecked independently by a Lean-verified checker
  (`Proofs/HeilbronnCheck.lean`, `Proofs/HeilbronnRecords.lean`).
- Upper bounds known: `H(3) = H(4) = 1/2`, `H(5..8)` exact (long case
  analyses, blocked as out of reach), `H(n) ≤ 1/(n - 1)` for `n ≥ 9`
  (Schwartz for odd `n`, Goldberg's sketch for even `n`), `Δ(3) = 1`,
  `Δ(4) = 1/3`, `Δ(5..7)` exact (blocked), `Δ(8) ≤ 35555/2^19`.
- Verified in Lean in this work (certificates pending maintainer
  verification): `H(3), H(4) ≤ 1/2`; `H(n) ≤ 1/(n - 1)` for odd
  `n = 9, 11, …, 35`; `Δ(3) ≤ 1`. With the witnesses, `H(3)`, `H(4)` and
  `Δ(3)` are settled.
- General theorems (`Proofs/HeilbronnBasic.lean`): invariance under
  relabelling and the symmetries of the square, `H(n + 1) ≤ H(n)` in the form
  of bounds, existence of an optimal configuration for every `n ≥ 3` on any
  nonempty compact region.
- Gaps and barriers:
  - Even `n ≥ 10`, `H(n) ≤ 1/(n - 1)`: not formalized. Correction
    (2026-11-29): an earlier version of this ledger said Goldberg's printed
    argument is incomplete. That was based only on the one-sentence summary
    in Leaps in Bounds' `literature/sources.yml` (an interior point, and the
    lines from it through the others cut the square into `n - 1` regions);
    Goldberg 1972 itself (Mathematics Magazine 45(3), 135-144) has not been
    read here. What is established is narrower: the argument as summarized
    does not by itself cover points in convex position, where the rays from an
    interior point span less than a half turn and the fan gives `n - 2`
    triangles. Whether the paper handles that case is unknown, so no error
    in it is claimed. A proof route that does cover it: if the points are not
    in convex position, the fan of `Extremal/Fan.lean` plus a pocket triangle
    at a reflex vertex of the fan polygon gives `n - 1` disjoint triangles; in
    convex position, the hull's L1 perimeter is at most 4 and some ear has
    area at most `8/n² ≤ 1/(n - 1)` for `n ≥ 7` (the inequality is not yet
    proved in Lean; it was checked by hand, see `EXTREMAL_ROADMAP.md`).
  - `Δ(4) ≤ 1/3`: the non-convex case is three sub-triangles summing to one
    triangle, each at most the whole by `abs_det2_le_one_of_triangle`; the
    convex-quadrilateral case needs an inequality not found yet (since
    proved in this library: `Heilbronn.triangle_convex_le`, `≤ 1/4`).
    Numerically (Nelder–Mead from 3000 starts) a convex quadrilateral in the
    triangle has some vertex triangle of at most `1/4` of its area, attained
    by `(1, 0), (1/2, 0), (0, 1/2), (t, 1 - t)`: the convex case has room, and
    the optimum `1/3` comes only from a point inside the triangle of the
    others (observation, not a proof).
  - `n = 5..8`: the published proofs are case analyses with symbolic
    computation; a certified branch and bound over boxes with interval
    arithmetic would be the route.
- Improving lower bounds: see the search section below.

## Rectilinear crossing number: `rectilinear-crossing-{n}`, n = 5..100

- Definition (trusted): `n` points, injective and no three collinear; pairs of
  disjoint edges whose closed segments meet, each pair once.
- Upper bounds: all certified as witnesses (Aichholzer's point sets). Lower
  bounds: none verified before this work.
- Verified in Lean in this work: `cr̄(K₅) ≥ 1` (Klein's theorem via a
  `decide` over the 2^10 orientation patterns of five points allowed by the
  three-term Grassmann–Plücker sign conditions: 384 patterns, each with a
  crossing pair), `cr̄(K₆) ≥ 3` (double counting over the six 5-subsets).
  With the witnesses (and the Lean upper bounds `upper_5`, `upper_6`),
  `cr̄(K₅) = 1` and `cr̄(K₆) = 3` are settled.
- `crossing_iff` (`Proofs/RectilinearCrossingCheck.lean`): in general
  position, two disjoint edges cross exactly when each separates the ends of
  the other, so the count depends only on the orientations; `crossCount`
  computes it from integer orientations, with `upperBound_of_check`.
- Gaps: `n ≥ 7` needs the Ábrego–Fernández-Merchant k-edge machinery (or a
  bridge to OpenAI's Harary–Hill formalization, see `notes/rectilinear-crossing.md`
  upstream); averaging gives only 7 for `n = 7`. Witness improvements for
  `n ≥ 28` would need long annealing runs (upstream notes list what failed).

## No-three-in-line: `no-three-in-line-{n}`

- Definition (trusted): `D(n)`, the most points of the `n × n` grid with no
  three collinear; `D(n) ≤ 2n` is verified for all `n` upstream.
- Open: `n = 75, 77` (lower 148 and 152 against 150 and 154). As of upstream
  notes no 2n-point solution is known there.
- In this work: a Lean-verified checker (`Proofs/NoThreeInLineCheck.lean`);
  a solver comparison and symmetric SAT attempts (below).

## Packing and covering (Priority 4), not started

`circle-in-square`, `disk-covering`, `square-packing`, `kissing-number` have
witness checkers upstream. A continuous-region certificate for disk covering
would combine a Voronoi or power-diagram partition (this library has exact
Voronoi cells) with a check that each cell lies in its disk, which for
polygonal cells reduces to vertex tests.

## Searches and their results (2026-11-29)

Full parameters are in the family notes of the Leaps in Bounds fork
(`notes/heilbronn-square.md`, `notes/heilbronn-triangle.md`,
`notes/no-three-in-line.md`). Budget: about 40 CPU-hours in all.

| Method | Targets | Outcome |
| --- | --- | --- |
| SLP from random starts, 10 min per n | Heilbronn, both regions, n = 8..36 | record reached only for square n = 8, 9 and triangle n = 8; elsewhere short by 1e-3 to 8e-3 |
| SLP from the record perturbed by 0.02 | same | returns to the record for square n ≤ 21, triangle n ≤ 16; the basins are narrower beyond |
| soft-min continuation, basin hopping from random starts | square n = 10, 12, 13; triangle n = 12 | no better than random starts (square n = 10 always ends at 0.0424906 against 0.0465374) |
| basin hopping from the record, 15 min per n | both regions, n = 14..36 | every run ends at the record: no improvement, none worse |
| SAT / CP-SAT / MILP, no symmetry, 300 s | no-three-in-line, n = 10..24 | CaDiCaL to n = 16, CP-SAT and HiGHS to n = 12 |
| SAT, quarter-turn symmetry | n = 16..52 | n ≤ 36 within 123 s; n = 40..52 not within 20 min |
| SAT, half-turn symmetry | open n = 75, 77 | no solution in 80 min each; stopped |

No candidate exceeded a record by more than the rounding of the certified
values (1e-11), and no lower bound was improved. The exact recheck caught
one modelling bug (diagonals with `n` points skipped as if they were rows).

## Results proved in this library (2026-11-29, extremal foundations)

All theorems below depend only on `propext`, `Classical.choice` and
`Quot.sound` (`klein_bool` on none), pinned in `Axioms.lean`. The definitions
of `Extremal/Heilbronn.lean` and `Extremal/Crossing.lean` restate Leaps in
Bounds' statements on this library's plane (`EuclideanSpace ℝ (Fin 2)` for
both; Leaps' crossing statement uses `ℝ × ℝ` and `Collinear`, equivalent to
`NoThreeCollinear` by `Triangle.nondegenerate_iff_not_collinear`). To submit
any of them, the proofs have to be moved into Leaps' `formal/` tree
(Lean v4.35.0, Mathlib only) against its trusted statements; that port is
not done.

| Constant | Proved here | Known best | Kind | Theorem | Commit |
| --- | --- | --- | --- | --- | --- |
| `heilbronn-square-{n}`, `n ≥ 7` | `H(n) ≤ 1/(n − 1)` | same (Schwartz for odd `n`; Goldberg for even `n`, whose paper is not read here) | formalization of the known bound, both parities, with a complete proof (fan plus pocket outside convex position, L1-perimeter ear inside) | `Heilbronn.square_upperBound_sub_one` | `a84d7ad` |
| `heilbronn-triangle-{n}`, `n ≥ 15` | `Δ(n) ≤ 1/(n − 1)` | none listed for `n ≥ 9` | elementary; stronger than any certified bound | `Heilbronn.triangle_upperBound_sub_one` | `a84d7ad` |
| `heilbronn-square-{n}`, `n ≥ 3` | `H(n) ≤ 1/(n − 2)` | `1/(n − 1)` for `n ≥ 9` (Schwartz, Goldberg); exact for `n ≤ 8` | weaker than known: formalization of a classical elementary bound | `Heilbronn.square_upperBound` | `aed5889` |
| `heilbronn-triangle-{n}`, `n ≥ 3` | `Δ(n) ≤ 1/(n − 2)` | none listed for `n ≥ 9`; the Lean strip bounds of the fork (`f524ce0`) are weaker for every `n ≥ 9` | elementary, folklore; stronger than any certified bound for `n ≥ 9` | `Heilbronn.triangle_upperBound` | `aed5889` |
| both families | optimum attained; relabelling, square symmetries, `n ↦ n + 1` | — | general facts | `exists_optimal_square`, `exists_optimal_triangle`, `isSpread_*`, `UpperBound.succ` | `7247ea7` |
| `rectilinear-crossing-5`, `-6` | `≥ 1`, `≥ 3` (exact with the known drawings) | `= 1`, `= 3` | formalization of known values | `crossings_ge_one`, `crossings_six_ge_three` | `be944ae` |
| `rectilinear-crossing-7` | `≥ 7` | `= 9` | weaker than known | `crossings_seven_ge_seven` | `d23f858` |
| `rectilinear-crossing-5`, `-6`, `-7` | `≤ 1`, `≤ 3`, `≤ 9` (drawings checked by the verified counter) | `= 1`, `= 3`, `= 9` | formalization; K5 and K6 now exact in this library | `exists_five_le_one`, `exists_six_le_three`, `exists_seven_le_nine` | `75de8b2`, `52cf83c` |
| `heilbronn-triangle-4` | `≥ 1/3`; `≤ 1/3` outside convex position | `= 1/3` | formalization, upper bound partial | `triangle_lowerBound_4`, `triangle_le_of_mem_triangle` | `7f321e1` |
| `heilbronn-triangle-4` | `= 1/3`; in convex position `≤ 1/4`, attained by a half-size parallelogram | `= 1/3` | formalization of the known value (convex case: Jin's parallelogram argument, with the ear's vertex stated) | `Heilbronn.triangle_eq_4`, `triangle_convex_le`, `triangle_convex_example` | `99b7ed6` |
| `rectilinear-crossing-7` | `= 9` | `= 9` | formalization of the known value, derived from k-edges (`e₀ = h`, a 1-edge bound, `crossings + Σ k(n−2−k)e_k = 3C(n,4)`) | `rectilinearCrossing_seven` | `21b1cef` |
| `rectilinear-crossing-8` | `≥ 18`; `cr = −42 + 9e₀ + 4e₁ + e₂` | `= 19` | weaker than known | `crossings_eight_ge_eighteen`, `crossings_eight_eq` | `b52a8be` |
| `rectilinear-crossing-{n}` | crossings = convex quadruples; `(n+1) c ≤ (n−3) cr̄` from `c` for `n` | — | general theorems | `crossings_eq_card_convexQuads`, `crossings_lower_succ` | `3812ee3`, `d23f858` |
| `no-three-in-line-{n}` | `D(n) ≤ 2n`, validity of subsets and symmetric images | `2n` (verified) | formalization of the trivial bound | `NoThreeInLine.card_le` | `47985df` |
| `heilbronn-square-{9..35}` | `H(9) ≤ 1/10`, …, `H(27) ≤ 32/1331`, …, `H(35) ≤ 1/56` | `1/(n − 1)` (Schwartz, Goldberg) | formalization combining Trela (`arXiv:2611.33233`, Thm 1.1) cubic ear `32/h³` (`sum_dirDet_le_four`, `exists_small_ear_cubic`) with `2n − h − 2` hull triangulation (`HeilbronnHull`), matching PR #174 | `Heilbronn.square_upper_cubic_9` .. `_35`, `square_radical_upper_cubic_9` .. `_35` | `Extremal/HeilbronnCubic.lean` |

The cubic Heilbronn bounds in `Extremal/HeilbronnCubic.lean` were implemented independently with AI assistance (Google Gemini) under direction of `yuiseki` from Trela (`arXiv:2611.33233`, Theorem 1.1) without copying any code from Trela's Lean files. `research/LeapsHeilbronnCompatCheck.lean` verifies `rfl` correspondence with `LeapsInBounds.Statements.Heilbronn.SquareRadicalUpperBound` inside `leaps-in-bounds/formal`; existing quadratic bounds remain untouched, and no unverified certificates have been added to PR #174 yet.

No new record: nothing above improves a bound that Leaps in Bounds lists as
known. `Δ(n) ≤ 1/(n − 2)` would be the first upper bound on the site for
`n ≥ 9` stronger than the fork's strip bounds, but it is elementary and
should be recorded as such.
