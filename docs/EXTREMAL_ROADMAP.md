# Foundations of extremal geometry: audit and roadmap

What this library proves about finite point configurations and extremal
problems, how it depends on the rest of the library, what was taken from the
Leaps in Bounds fork (`yuiseki/leaps-in-bounds`), and what is missing. The
modules are in `LeanComputationalGeometry/Extremal/`. Leaps in Bounds is not a
dependency; its definitions are restated where needed.

## 1. Results from yuiseki/leaps-in-bounds, classified

| Commit | Content there | Class | Here |
| --- | --- | --- | --- |
| `3de8333` | rectangle bound `area ≤ wh/2`, strips, `H(2m+1) ≤ 1/(2m)`, `Δ(3) ≤ 1` | 3 (problem-specific), with a general lemma (box bound) not yet added | the general route here is the fan (`Extremal/Fan.lean`); the strip and box lemmas stay specific |
| `daf7e02` | Klein's theorem by `decide`, `cr̄(K₅) ≥ 1`, `cr̄(K₆) ≥ 3` | 2 (general: Grassmann–Plücker sign conditions) + 3 (the counts) | `orient_plucker`, `gp_of`, `klein`, `crossings_ge_one`, `crossings_six_ge_three` |
| `c5306f6` | executable Heilbronn lower-bound checker with soundness | 2 (exact predicate ↔ real statement) | partly: `heilbronnArea_toPoint2D` connects `orientI`; the checker itself is not ported |
| `def89fc` | 68 certified lower bounds rechecked by that checker | 3 | not ported (certificate data) |
| `11f79d5` | shared triple loop; no-three-in-line checker | 2 (the triple loop) + 3 | `Extremal/NoThreeInLine.lean` (validity, subsets, `2n`, symmetries); the loop is not needed here yet |
| `1f6a8d0` | invariance, monotonicity in `n`, existence of the optimum | 2 | `Extremal/Maximin.lean`, generalized to any continuous triple score |
| `5bb47b7` | `crossing_iff`, integer crossing counter | 1 (already here as `intersects_iff_crossTest_of_generalPosition`) + 3 (counter) | reused, not reproved |
| `f524ce0` | strip upper bounds for `Δ(9..36)` | 3 | superseded by `Δ(n) ≤ 1/(n − 2)` (`triangle_upperBound`), stronger for every `n ≥ 9` |
| `38402ce` | search notes | records | summarized in `LEAPS_IN_BOUNDS.md` |

Class 1: already a general theorem here. Class 2: general mathematics now
added here. Class 3: specific to one problem or its certificates.

## 2. Dependency structure

```
Point2D, orient (Orientation.lean), orientI (Exact.lean)
 ├─ Triangle.toSet, interior by signs (Triangle.lean)
 │   ├─ Extremal/Area      volume of a triangle = |orient| / 2; area additivity; averaging
 │   │   └─ Extremal/Fan   n − 2 interior-disjoint triangles; small triangle in convex K
 │   │       └─ Extremal/Heilbronn  H(n), Δ(n) ≤ 1/(n − 2)
 │   └─ Extremal/OrderType  Grassmann–Plücker, order type, 4 points convex ⇔ one crossing
 │       └─ Extremal/Crossing  Klein, K5, K6, crossings = convex quadruples, double counting
 ├─ Segment (intersects_iff_crossTest_of_generalPosition) ──┘
 ├─ Extremal/Maximin  existence, relabelling, deletion, maps (any continuous triple score)
 │   └─ Extremal/Heilbronn (basic facts by Iff.rfl)
 └─ Extremal/NoThreeInLine (orientI on the grid)
```

## 3. Status by priority

- P1 finite configurations: configurations are `Fin n → Point2D`; general
  position is the problem's own hypothesis (`NoThreeCollinear` for fans and
  crossings, `GridCollinear` on the grid, `Segment.GeneralPosition` for two
  segments), deliberately not unified. Relabelling, restriction and deletion
  are reindexings (`orderType_comp`, `IsSpread3.of_succ`,
  `crossings_succAbove`). Transformations: orientation scales by the
  determinant of a linear map (`orient_linear_map`), translations keep it.
  Missing: the configuration's diameter and hull as named objects, distances
  under similarity (Transform.lean has rotations).
- P2 triangulation and area: done as needed for the bounds. The volume of a
  closed triangle is `|orient| / 2` (`volume_toSet`, degenerate included);
  interior-disjoint triangles in `K` have total area at most `volume K`
  (`sum_volume_le`, boundaries may be shared); one of `m` has area at most
  `volume K / m` (`exists_area_le`); `n ≥ 3` points with no three on a line
  carry `n − 2` interior-disjoint triangles (`exists_fan`). Missing: a
  triangulation covering the hull (`2n − h − 2` triangles), and the audit of
  the existing combinatorial triangulation certificates (`Certificate.lean`)
  against measure; the fan does not need either.
- P3 convex polygons: done for the bounds (second mission, `a84d7ad`):
  `chain_convex` (local left turns plus angular order give left turns at
  every triple), `sum_abs_lf_eq` (every linear functional is unimodal: total
  variation = 2 × range), `l1_perimeter_eq` (L1 perimeter = 2(width +
  height)), `l1_perimeter_le`, `exists_small_triangle_of_convexChain`.
  Earlier state: `exists_small_ear` (any closed polygon with
  L1 perimeter at most `L` has an ear of area at most `L²/(2n²)`, from
  `|u_x v_y − u_y v_x| ≤ ‖u‖₁ ‖v‖₁` and averaging) is proved. Missing: the
  L1 perimeter bound `2(w + h)` for a convex polygon in a `w × h` box
  (unimodality of the coordinates), which with it would give `8/n²` in the
  unit square and close the convex case of `H(n) ≤ 1/(n − 1)` for `n ≥ 7`.
  The `8/n²` bound was also tested numerically (SLSQP, 60 starts per `n`):
  the largest smallest ear of a convex `n`-gon in the unit square is at most
  `0.6 · 8/n²` for `n = 5..16` (`1/128 = 2/16²` at `n = 16`); no
  counterexample.
- P4 order types: done to the extent used. `orient_plucker`, `orient_four`,
  `orderType` with its invariances, `convexPosition4_iff` (a 16-case sign
  analysis; numerically the 14 sign patterns allowed by `orient_four` are
  exactly the realizable ones). Point-in-triangle by signs
  (`mem_toSet_iff_signs`). Chirotope axioms beyond the three-term relation
  and realizability are not formalized and not claimed.
- P5 maximin: `Extremal/Maximin.lean` (existence on compact regions,
  relabelling, deletion, maps). Discrete problems (crossings, grid sets) use
  their own finite counting, not this theory.
- P6 Heilbronn: definitions restated from Leaps in Bounds; existence,
  invariance, monotonicity derived from P5 by `Iff.rfl`; `H(n) ≤ 1/(n − 2)`
  and `Δ(n) ≤ 1/(n − 2)` for all `n ≥ 3`, and `volume K / (n − 2)` on any
  convex `K`, from P2; `H(n) ≤ 1/(n − 1)` for every configuration that is not
  a convex chain (`square_le_of_not_convex`, any `n ≥ 3`). Not done: the
  convex-chain case of `H(n) ≤ 1/(n − 1)`, `Δ(4) = 1/3`, `H(5..8)`.
- P7 crossing number: `crossings_eq_card_convexQuads`, Klein, `K₅ ≥ 1`,
  `K₆ ≥ 3`, `crossings_lower_succ`, `K₇ ≥ 7` (true value 9). Upper bounds
  by explicit drawings are in the Leaps fork, not ported.
- P8 no-three-in-line: validity, subsets, `2n`, symmetry maps. The SAT
  encoding is not formalized.
- P9 packing and covering: the general theory (separation, pigeonhole against
  coverings, maximal packings cover, packing numbers bound covering numbers)
  is in `Extremal/Configuration.lean`; exact covering radii of convex polygons
  by finitely many sites are computed in `VoronoiCover.lean` (see 4f). Disk
  covering of a square with optimal radii is not attempted.

## 4. Barriers found

- `Δ(4) ≤ 1/3`. If one point is in the triangle of the other three, the
  three small triangles add up to it, and one has at most a third of an area
  at most the region's. For four points in convex position the fan gives
  only two triangles (bound `1/2`). Numerically (Nelder–Mead, 3000 starts)
  some vertex triangle of a convex quadrilateral in the triangle has at most
  `1/4` of its area, attained by `(1,0), (1/2,0), (0,1/2), (t,1−t)`; no
  proof yet. Area counting cannot give it: a convex quadrilateral can have
  area close to the region's, so a proof must use where the quadrilateral
  sits, not only its area.
- `H(n) ≤ 1/(n − 1)`. Outside convex position it is now proved
  (`exists_fan_pocket_or_convex`, `square_le_of_not_convex`): either the fan
  polygon has a reflex vertex and the pocket triangle there is
  interior-disjoint from all `n − 2` fan triangles (it lies across the two
  shared edges, and strictly inside the angle from `Q_{k−1}` to `Q_{k+1}` by
  two barycentric identities), giving `n − 1` triangles, or every
  consecutive triple turns left (`ConvexChain`). The convex-chain case
  remains. In convex position: the L1 perimeter of a convex polygon in `[0,1]²` is at
  most 4 (each coordinate goes up and down once), an ear's area is at most
  half the product of the L1 lengths of its two sides
  (`|u_x v_y − u_y v_x| ≤ ‖u‖₁ ‖v‖₁`), and averaging over consecutive pairs
  gives an ear of area at most `8/n²`, which is at most `1/(n − 1)` when
  `n² − 8n + 8 ≥ 0`, that is `n ≥ 7`. Needs P3 (unimodality of coordinates
  along a convex polygon).
- Goldberg's even-`n` argument: see the correction in `LEAPS_IN_BOUNDS.md`;
  the paper has not been read, so no error is claimed.
- Crossing number `n ≥ 7`: averaging from smaller `n` is too weak (`K₇ ≥ 7`
  against 9); the known values need k-edge bounds or exhaustive order-type
  enumeration.

## 4b. Closed in the second mission

- `H(n) ≤ 1/(n − 1)` for every `n ≥ 7` (`square_upperBound_sub_one`) and
  `Δ(n) ≤ 1/(n − 1)` for every `n ≥ 15` (`triangle_upperBound_sub_one`):
  `le_of_not_convex` (fan plus pocket) or `le_of_convexChain` (ear of area
  `≤ 8/n²`). `8/n² ≤ 1/(n − 1)` needs `n ≥ 7`; `8/n² ≤ (1/2)/(n − 1)` needs
  `n ≥ 15`. For `n ≤ 6` (square) the exact values are the literature's.

## 4c. Closed or advanced in the third mission

- Triangulation (P2/P3 of the third mission): `exists_triangulation` (Graham
  scan: fan from the lexicographically first point, then a pocket triangle
  per removed reflex vertex): `n ≥ 3` points with no three collinear and `h`
  hull vertices (`hullCount`: points not in the hull of the others) carry
  `2n − h − 2` interior-disjoint triangles inside the hull.
  `exists_small_triangle_hull`: `A_min ≤ area(conv X)/(2n − h − 2)`;
  `Heilbronn.le_of_hullCount`: `b ≤ volume K / (2n − h − 2)`. Covering
  and the equality of areas were closed in the fourth mission (4d).
- `Δ(4)`: `≥ 1/3` (`triangle_lowerBound_4`); `≤ 1/3` when a point lies in
  the triangle of the others or three are collinear
  (`triangle_le_of_mem_triangle`). The convex case was closed in the fourth
  mission (4d).
  Candidate lemma, numerically true on 263179 random convex quadrilaterals:
  the smallest vertex triangle has area at most `area(T) − area(Q)`; with
  `min ≤ area(Q)/2` it gives `1/3`.
- Crossing number: verified integer counter (`crossings_eq_countI`) and
  explicit drawings: `cr̄(K₅) = 1`, `cr̄(K₆) = 3` now fully in this library;
  `7 ≤ cr̄(K₇) ≤ 9`; `cr̄(K₇) = 9` was closed in the fourth mission (4d).

## 4d. Fourth mission: triangulation, convex geometry, k-edges

- Complete triangulation in general position
  (`exists_triangulation_full`, `Extremal/TriangulationFaces.lean`): for
  `n ≥ 3` points with no three collinear, `2n − h − 2` counterclockwise
  triangles on the points, every point a vertex, disjoint interiors, union
  equal to the convex hull, areas adding up to its Lebesgue measure, and any
  two meeting in the empty set, one shared vertex or one shared edge.
  Ingredients: the scan now carries "the triangles cover the current fan"
  (`cover_step`: the new fan triangle at `prv b` splits at `Q_b` into two old
  fan triangles and the pocket, `tri_split`); the final polygon is convex
  (`noReflex_convex`, from `chain_convex`) and its fan is its hull
  (`fanCover_of_mem_hull`); the hull of all points is the hull of `P` and the
  final vertices (the scan invariant). Edge to edge: a separating line
  (Hahn–Banach on the interiors, `exists_separating_line`), faces of a convex
  hull (`mem_convexHull_face`), at most two points on a line
  (`orient_eq_zero_of_level`). Degenerate inputs (three collinear points,
  repeated points) are not covered.

- k-edges (`Extremal/KEdge.lean`): `leftCount x i j` (points strictly left
  of `x i → x j`), `edgeLevel` (the smaller side), `kEdges`, `ek`, `ekLe`.
  General position is a hypothesis of the theorems, not of the definitions;
  each undirected edge is listed once (`i < j`). Proved: the two sides hold
  `n − 2` points; `2k ≤ n − 2`; `Σₖ e_k = C(n, 2)`; invariance under
  relabelling, reflection and affine maps. `crossings_add_sum_ek`:
  `crossings + Σₖ k (n − 2 − k) e_k = 3 C(n, 4)` in general position, by
  counting arrangements `(i, j, k, l)` with `k`, `l` on the two sides of
  `ij`: a 4-subset in convex position arises twice, any other three times
  (`sep_count`, a 16-case sign check with `orient_four`), reusing
  `crossings_eq_card_convexQuads` and `convexPosition4_iff`.

- 0-edges and `cr̄(K₇) = 9` (`Extremal/KEdgeHull.lean`): `e₀ = h`
  (`ek_zero_eq_hullCount`; directed hull edges leave hull vertices, one per
  vertex, found by separating the vertex from the others and taking the
  angularly last point); `e₀ ≥ 3` (`three_le_ek_zero`). For `n ≥ 5`,
  `h (max 3 (h − 1) + 2) ≤ e₁ + h²` (`ek_one_bound`: the 0-edges of the set
  without a hull vertex `v` are 0-edges or 1-edges whose lone point is `v`).
  Consequently `E_{≤1} ≥ 9` for `h = 3` and `h ≥ 5`, and `E_{≤1} ≥ 8` for
  `h = 4` (`ekLe_one_ge`); the full `E_{≤1} ≥ 9` (Lovász–Vesztergombi–
  Wagner–Welzl, Ábrego–Fernández-Merchant) is not proved for `h = 4`.
  It is not needed for `K₇`: with `crossings = −21 + 6h + 2e₁` (from
  `crossings_add_sum_ek` and `Σ e_k = 21`), `h = 4` needs only `e₁ ≥ 3`.
  `rectilinearCrossing_seven`: every 7 points in general position give at
  least 9 crossings, and the drawing of `exists_seven_le_nine` gives 9. This
  is a formalization of a known value, derived from the general k-edge
  theory rather than a case enumeration.

- `Δ(4) = 1/3` (`Extremal/HeilbronnFour.lean`, `triangle_eq_4`). Inner
  point: three sub-triangles. Convex position: Kai Jin's argument (arXiv
  1711.00181, Lemma 1.2): for the ear `ABC` no larger than its neighbours,
  `D' = A + C − B` is in triangle `ACD`, so the parallelogram `ABCD'` is in
  the region, and a parallelogram in a triangle has at most half its area
  (`parallelogram_le`, via the hexagonal-norm bound `|det| ≤ N(u) N(v)`).
  This gives `≤ 1/4` in convex position (`triangle_convex_le`), attained
  (`triangle_convex_example`). Jin's write-up takes "the smallest triangle"
  without fixing its middle vertex; the containment needs the ear form, as
  stated here. The earlier candidate lemma (`min ear ≤ area(T) − area(Q)`)
  was not needed and remains unproved.

- Literature on `E_{≤k}` (read only through the abstract and the
  statement in Microsoft Research TR-2003-06, Lovász, Vesztergombi, Wagner,
  Welzl, "Convex quadrilaterals and k-sets", Contemp. Math. 342 (2004)):
  for `n` points in general position and `k < n/2`, the number of
  `(≤ k)`-sets is at least `3 C(k + 1, 2)`. A `j`-set is cut off by a line
  through two points with `j − 1` or `j` points on that side depending on the
  convention; in the edge convention used here (an edge with `j` points on its
  smaller side) this reads `E_{≤k} ≥ 3 C(k + 2, 2)` for `k < (n − 2)/2`,
  proved independently by Ábrego and Fernández-Merchant (Graphs Combin. 21
  (2005), "A lower bound for the rectilinear crossing number"). The two
  conventions differ by one in `k`; this library proves the cases `k = 0`
  (`e₀ = h ≥ 3`) and `k = 1` except `h = 4` (`ekLe_one_ge`), not the general
  statement. The general proofs use rotation (allowable sequences); that is
  the next barrier for `cr̄(K₈) = 19`, `cr̄(K₉) = 36`.

- Width (`Extremal/Width.lean`): `supportFn`, `widthFn`; total variation
  of a linear functional around a convex polygon is twice the width
  (`sum_abs_lf_eq_two_width`), the circumscribed rectangle in any orientation
  (`rect_perimeter_eq`), translation, linear-map covariance, rotation and
  scaling (`widthFn_translate`, `supportFn_matMap`, `widthFn_rotate`,
  `widthFn_scale`). Not done: Cauchy's perimeter formula, rotating calipers.
- Larger `n`: `crossings_eight_eq`: `cr = −42 + 9 e₀ + 4 e₁ + e₂` for eight
  points; `crossings_eight_ge_eighteen` (`cr̄(K₈) ≥ 18`, by averaging from
  `K₇`). The known value 19 is out of reach of `E_{≤k} ≥ 3 C(k + 2, 2)`
  alone: in `cr = −42 + 5 E_{≤0} + 3 E_{≤1} + E_{≤2}` it gives 18.

## 4e. Fifth mission: hull vertex count against the triangulation

- `exists_hull_chain` (`Extremal/Triangulation.lean`): the `h = hullCount x`
  hull vertices of `n ≥ 3` points in general position, enumerated from the
  scan's base point, form a `ConvexChain`.
- `Extremal/HeilbronnHull.lean`: with `b > 0` the least area,
  `b ≤ area(K)/(2n − h − 2)` (triangulation, `le_of_hullCount`) and the hull
  polygon has an ear of area at most `8/h²` in the unit square (L1 perimeter
  `≤ 4`) or `9/(2h²)` in the unit triangle (hexagonal norm
  `N(u) = (|u.x| + |u.y| + |u.x + u.y|)/2`, the norm whose unit ball is the
  difference body of the triangle: perimeter `≤ 3` by unimodality of `x`, `y`
  and `x + y`, and `|det(u, v)| ≤ N(u) N(v)`, `abs_cross_le_hexn`).
  `square_upperBound_hull` / `triangle_upperBound_hull` turn a finite check
  over `h ∈ [3, n]` (`decide` on naturals) into `H(n) ≤ p/q`, `Δ(n) ≤ p/q`.
- Values `max_h min(1/(2n − h − 2), 8/h²)` (square) and
  `max_h min(1/(2n − h − 2), 9/h²)` (triangle, as a fraction of its area):
  square `n = 9`: `1/8` (Kung's value), `n = 10`: `1/10`, `12`: `2/25`,
  `14`: `8/121`, …, `36`: `1/50`; below `1/(n − 1)` for every `n ≥ 10`, of
  order `1/(2n − √(16 n))`. Triangle `n = 9`: `1/8`, …, `36`: `1/49`; no
  upper bound was listed for `Δ(n)`, `n ≥ 9`, on Leaps in Bounds.
- Literature check (2026-11-30): Leaps in Bounds' completed Heilbronn
  reviews list `1/(n − 1)` (Kung 1970, Goldberg 1972) as the best upper bound
  for the square, `n = 9..36`; a web search found only asymptotic
  improvements (Roth, Komlós–Pintz–Szemerédi, Cohen–Pohoata–Zakharov 2023).
  The argument is elementary, so prior appearance cannot be excluded.

## 4f. Sixth mission: general theory, intervals, covering

- `Extremal/Configuration.lean`: a score of any arity `k` on embeddings
  `Fin k ↪ Fin n` (`IsSpread`), so relabelling needs no symmetry of the score;
  existence of optima on compact regions (`exists_optimal`); the triple theory
  is `k = 3` (`isSpread3_iff`). Separation in a metric space: pigeonhole against
  `m < n` balls (`IsSep.le_of_cover`), the optimum tends to zero in a compact
  set (`IsSep.eventually_le`), a separated configuration that cannot be
  extended covers (`IsSep.cover_of_maximal`), and if no `n + 1` points are
  `δ`-separated then at most `n` points cover at radius `δ`
  (`exists_cover_of_not_isSep`).
- `Interval/`: exact rational intervals, the fundamental theorem of interval
  arithmetic (`IExpr.ieval_mem`), isotonicity (`IExpr.ieval_mono`), a verified
  bisection prover (`provePos_sound`) and branch-and-bound lower bound
  (`lowerBound_le`). The robust-separation example proves that every point of
  one box is far from every point of another, which is the form a
  configuration bound with rational slack takes. Interval proofs of Heilbronn
  lower bounds over neighbourhoods of a configuration are the intended use; not
  done yet.
- `VoronoiCover.lean`: covering radius of a convex polygon by sites, exactly
  (`coverRadius_eq`), by the farthest generator of each clipped cell. Unlike the
  spherical covering checker in LeanGeodesy (`CoveringCert.lean`, a box
  subdivision with slack), this reaches the true value, because the pieces are
  the cells themselves.

## 4g. Seventh mission: cubic `32/h³` ear bound and Heilbronn square bounds (`N = 9..35`)

- **Module**: `LeanComputationalGeometry/Extremal/HeilbronnCubic.lean` (keeping all
  existing quadratic theorems in `Ear.lean`, `ConvexPolygon.lean`, `Heilbronn.lean`,
  and `HeilbronnHull.lean` unmodified).
- **Mathematical source & independence**: formalizes the cubic ear bound
  `32 / h³` from Theorem 1.1 of S. Trela, *"The smallest vertex triangle in a
  fixed polygon"*, arXiv:2611.33233, combined with `HeilbronnHull`'s triangulation
  count `2n - h - 2`. Implemented independently on top of `StrictlyConvexSeq`,
  `l1_perimeter_le`, `no_valley`, `rotSeq_convex`, `ConvexChain`, and `Heilbronn`;
  no code was copied from Trela's supplementary Lean repository.
- **AI provenance**: proof route and Lean implementation prepared with AI
  assistance (Google Gemini) under direction of `yuiseki`.
- **Proof route**:
  1. Edge vectors `edgeVec`, positive `L¹` lengths `edgeL1` (`edgeL1_pos`),
     normalized directions `edgeDir` with `l1 (edgeDir V i) = 1` (`l1_edgeDir`),
     and consecutive determinants `dirDet V i = cross (edgeDir V i) (edgeDir V (i + 1))`.
  2. Strict positivity `0 < dirDet V i` (`dirDet_pos`) from `rotSeq_convex`.
  3. Unimodality of `y` (`exists_y_monotone_split`) splits the normalized edges
     into an upper half (`0 ≤ u.y`, `0 < cross u v ≤ u.x - v.x`) and lower half
     (`u.y ≤ 0`, `0 < cross u v ≤ v.x - u.x`) plus two transitions (`+2` each),
     telescoping all `x`-terms to prove the winding-once bound
     `∑ i, dirDet V i ≤ 4` (`sum_dirDet_le_four`).
  4. Combining `∑ ℓᵢ ≤ 4` (`l1_perimeter_le`), `∑ ℓᵢ₊₁ ≤ 4`, and `∑ qᵢ ≤ 4`
     gives an index with `ℓᵢ + ℓᵢ₊₁ + qᵢ ≤ 12 / h`, and three-variable AM–GM
     (`mul_three_le_cube_div_27`) gives `area ≤ 32 / h³` (`exists_small_ear_cubic`,
     `exists_small_triangle_of_convexChain_cubic`).
  5. Connection to `HeilbronnHull` (`le_of_convexChain_cubic`, `square_le_hull_cubic`,
     `square_upperBound_hull_cubic`) and Leaps in Bounds `SquareRadicalUpperBound`
     compatibility (`squareRadicalUpperBound_hull_cubic`), deriving all 27 upper
     bounds for `N = 9..35` (`square_upper_cubic_9..35`,
     `square_radical_upper_cubic_9..35`, matching PR #174's exact rationals:
     `9: 1/10`, `10: 1/11`, …, `27: 32/1331`, …, `35: 1/56`) via `decide`.
- **Trusted statement compatibility**: `research/LeapsHeilbronnCompatCheck.lean`
  confirms by `rfl` in `leaps-in-bounds/formal` that `Plane`, `area`, `unitSquare`,
  `IsSpread`, `UpperBound`, `radical`, and `SquareRadicalUpperBound` match
  `LeapsInBounds.Statements.Heilbronn` and `Radical`.

## 5. Next smallest steps

1. Done (`exists_fan_pocket_or_convex`).
2. Lean: for a `ConvexChain`, unimodality of `x` along a polygon whose consecutive turns are all
   left (orientation positive), then the L1 perimeter bound `2(w + h)`.
3. A proof (on paper first) of the convex case of `Δ(4) ≤ 1/3`.
4. Port the executable Heilbronn checker to `IPoint`/`orientI` with a
   soundness theorem against `Heilbronn.LowerBound`, for rational lower
   bounds proved here.
