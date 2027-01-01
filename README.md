# LeanComputationalGeometry

Machine-checked computational geometry of the plane, in Lean 4 with Mathlib,
with first steps into space (ℝ³), the sphere (S²) and arbitrary dimension.

LeanComputationalGeometry formalises the predicates and constructions that
planar computational geometry is built from (orientation, segment
intersection, triangles, polygons, signed area) and proves them correct
against Mathlib's definitions of the plane, segments, convex hulls,
collinearity and affine independence. The library has no `sorry`, no `admit`
and no `axiom` of its own (see [Axioms and proofs](#axioms-and-proofs)).

It is the third of three sibling libraries that share one plane:

| Library | Responsibility |
| --- | --- |
| [LeanGeodesy](https://github.com/yuiseki/LeanGeodesy) | Earth, ellipsoid, geodesics, projections, CRS, tiles: bringing the Earth to the plane |
| LeanComputationalGeometry | orientation, segments, polygons, winding, triangulation, clipping: computing geometry in the plane |
| [LeanGeospatial](https://github.com/yuiseki/LeanGeospatial) | topology, RCC8, DE-9IM, SFA, GeoSPARQL: what follows logically from spatial relations |

LeanGeospatial does not compute geometry, and that stays so: segment
intersection, point-in-polygon, triangulation and the like belong here.
Planar computational geometry does not belong in LeanGeodesy either.

## Mathematical model

The plane is Mathlib's `EuclideanSpace ℝ (Fin 2)`.

```lean
abbrev Point2D := EuclideanSpace ℝ (Fin 2)
```

is a reducible abbreviation, not a new type, so `ComputationalGeometry.Point2D`,
`Geospatial.Point2D` and `Geodesy.E2` are the same type by `rfl`, and a point
from either sibling library is a point here without conversion.
`Point2D.x`, `Point2D.y` read coordinates and `Point2D.mk x y` builds a point.

| Notion | Definition |
| --- | --- |
| `cross u v` | `u.x * v.y - u.y * v.x` |
| `orient a b c` | `cross (b - a) (c - a)`, twice the signed area of the triangle `a b c` |
| `Segment` | two endpoints `p q`, possibly equal |
| `Segment.toSet` | Mathlib's `segment ℝ p q` |
| `Segment.relInterior` | Mathlib's `openSegment ℝ p q` |
| `Triangle` | three vertices `a b c` in order |
| `Triangle.toSet` | Mathlib's `convexHull ℝ {a, b, c}` |
| `RawPolygon` | `n` vertices `Fin n → Point2D`, joined cyclically by `finRotate` |
| `RawPolygon.IsSimple` | at least three vertices, no zero-length edge, consecutive edges meeting only at their vertex, other edges disjoint |
| `RawPolygon.signedArea2` | the shoelace sum `∑ cross (vertex i) (vertex (next i))` |
| `RawPolygon.IsCCW`, `IsCW` | `0 < signedArea2`, `signedArea2 < 0` |
| `RawPolygon.reverse` | the ring traversed the other way, its edges reversed (`reverse_edge`) |
| `edgeContribution p a b` | the edge `a → b` on the horizontal ray from `p` to the right: `+1` upward (`a.y ≤ p.y < b.y`, `orient a b p > 0`), `-1` downward (`b.y ≤ p.y < a.y`, `orient a b p < 0`), else `0` |
| `RawPolygon.windingNumber P p` | the sum of the edges' contributions |
| `RawPolygon.OnBoundary P p` | `p` is on some edge segment |
| `RawPolygon.region P` | `OnBoundary P p ∨ windingNumber P p ≠ 0`: the closed region, nonzero rule |
| `RawPolygon.openRegion P` | `¬ OnBoundary P p ∧ windingNumber P p ≠ 0`: the open region |
| `SimplePolygon.toRegion`, `toOpenRegion`, `boundary` | the above for a simple polygon |
| `RawPolygon.earTriangle P i` | `⟨prevVertex i, vertex i, nextVertex i⟩`, the vertex and its two neighbours |
| `RawPolygon.earDiagonal P i` | the segment from `prevVertex i` to `nextVertex i` |
| `ConvexVertex`, `ReflexVertex`, `LocallyDegenerate` | `orient (prevVertex i) (vertex i) (nextVertex i)` is `> 0`, `< 0`, `= 0` |
| `RawPolygon.IsEar P i` | vertex `i` is convex and no other vertex lies in the closed ear triangle |
| `RawPolygon.removeEar P i` | the ring without vertex `i`, its neighbours joined by the ear diagonal |
| `RawPolygon.WindsZeroOrOne P` | off the boundary, `windingNumber P p` is `0` or `1`; for a simple polygon, the same as being counterclockwise (`IsSimple.isCCW_iff_windsZeroOrOne`) |
| `RawPolygon.chain P i k` | the `k + 1` vertices from vertex `i` on, `k` edges of `P`, closed up by the segment back to vertex `i` |
| `RawPolygon.IsDiagonal P i k` | `2 ≤ k`, `k + 2 ≤ n`, and the open segment from vertex `i` to the vertex `k` steps on lies in `openRegion P` |
| `RawPolygon.earClip P` | a list of triangles: with `4 ≤ n` and an ear, that ear's triangle followed by `earClip` of the ring without it; with `n = 3`, the triangle itself; otherwise none |
| `RawPolygon.idxTriangle P t` | the triangle with corners the vertices at the indices `t = (a, b, c)` |
| `RawPolygon.IsTriangulation P ts` | every index triangle of `ts` counterclockwise, and for all indices `u`, `v` the sides of `ts` from `u` to `v` minus those from `v` to `u` equal the same count for the polygon's edges |
| `SimplePolygon.reverse P`, `SimplePolygon.orientCCW P` | the polygon traversed the other way; the polygon traversed counterclockwise (itself, or reversed if clockwise) |

Polygons are kept at three levels:

1. raw ring data (`RawPolygon`, built from a list by `RawPolygon.ofList`),
   about which nothing is assumed;
2. simple polygons (`RawPolygon.IsSimple`, the subtype `SimplePolygon`);
3. region semantics: the closed and open regions under the nonzero winding
   rule. They are defined for any ring, but this library takes them to mean
   the region a polygon bounds only for simple polygons
   (`SimplePolygon.toRegion`); for self-intersecting rings no claim is made.

The half-open intervals in `edgeContribution` count a crossing through a
vertex once. The winding number is not trusted on the boundary (an edge
whose line passes through `p` counts `0`), so the boundary is added to the
closed region and removed from the open one explicitly.

Decisions that a program would make are stated as propositions over the
reals (`CrossTest`, `IntersectTest`, `Triangle.ContainsTest`), separate from
the geometric notions they decide (`ProperlyIntersect`, `Intersects`,
membership in `Triangle.toSet`), and theorems connect the two. Constructions
are definitions with their properties as separate theorems: `crossingPoint`
is a formula, and `crossingPoint_mem_relInterior` says where it lies.

## What is proved

### Orientation

| Result | Theorem |
| --- | --- |
| `orient` is a 2×2 `Matrix.det` | `orient_eq_det` |
| it vanishes exactly on Mathlib's `Collinear ℝ {a, b, c}` | `orient_eq_zero_iff_collinear` |
| it is nonzero exactly on `AffineIndependent ℝ ![a, b, c]` | `orient_ne_zero_iff_affineIndependent` |
| swapping two arguments negates it | `orient_swap₁₂`, `orient_swap₂₃`, `orient_swap₁₃` |
| a cyclic permutation keeps it | `orient_rotate` |
| translation keeps it | `orient_add_vec` |
| it interpolates linearly along a line | `orient_lineMap`, `orient_lineMap₁` |
| it is the triangle's shoelace sum | `orient_eq_cross_sum` |

### Symbolic perturbation

Simulation of Simplicity with points moved along the moment curve, `p_i + ε (i, i²)`: the perturbed
orientation is `c₀ + c₁ ε + c₂ ε²` with `c₂ = (j - i)(k - i)(k - j)`, and `orientSoS` is the sign of
the first nonzero coefficient, computed exactly on integers.

| Result | Assumptions | Theorem |
| --- | --- | --- |
| The perturbed orientation is that polynomial | none | `orient_pert`, `sosCoeff₂_eq` |
| No degeneracy survives | distinct indices | `orientSoS_ne_zero` |
| Nondegenerate answers are unchanged | `orientI a b c ≠ 0` | `orientSoS_of_ne_zero` |
| The answer is the sign of the perturbed orientation for every `ε ∈ (0, ε₀)` | distinct indices | `orientSoS_spec`, `quad_sign_eventually` |
| Swapping two points negates it | none | `orientSoS_swap₁₂` |

Only the orientation test is perturbed; perturbed InCircle and the propagation of the perturbation
through whole algorithms are not formalised.

### Segments

Each theorem states the cases it covers.

| Result | Assumptions | Theorem |
| --- | --- | --- |
| The strict orientation test decides proper intersection (lines not parallel, open segments meet) | none | `properlyIntersect_iff_crossTest` |
| The crossing point lies inside both segments | `Straddles` | `crossingPoint_mem_relInterior`, `crossingPoint_comm` |
| The strict test decides intersection; touching cannot happen | `GeneralPosition` (no endpoint on the other segment's line) | `intersects_iff_crossTest_of_generalPosition` |
| The classical test (strict test, or an endpoint on the other segment) decides intersection | none: endpoint touching and collinear overlap included | `intersects_iff_intersectTest` |
| A point is on a segment exactly when it is collinear with the endpoints and each coordinate lies between theirs | none: degenerate segments included | `mem_toSet_iff` |

### Distances and circles

Distances are compared through squared distances, without square roots; the InCircle predicate is
a 3×3 `Matrix.det`, and its sign is proved to say where a point lies relative to the unique circle
through three points.

| Result | Assumptions | Theorem |
| --- | --- | --- |
| `sqDist` is the square of Mathlib's distance, so distance comparisons are squared-distance comparisons | none | `dist_sq_eq_sqDist`, `dist_lt_dist_iff_sqDist`, `dist_le_dist_iff_sqDist`, `dist_eq_dist_iff_sqDist` |
| `dot` is Mathlib's inner product | none | `inner_eq_dot` |
| The projection onto the line through `a`, `b` lies on Mathlib's `line[ℝ, a, b]`, is orthogonal, and is the closest point of the line | `a ≠ b` for the last two | `projLine_mem_line`, `dot_sub_projLine`, `dist_projLine_le` |
| The circumcenter is equidistant from the vertices and the only such point; exactly one Mathlib sphere passes through them | `orient a b c ≠ 0` | `sqDist_circumcenter_b`, `sqDist_circumcenter_c`, `eq_circumcenter`, `existsUnique_sphere`, `center_eq_of_mem` |
| `inCircle a b c d = orient a b c * (R² - |d - u|²)` | `orient a b c ≠ 0` | `inCircle_eq_mul` |
| For a counterclockwise triangle, `inCircle` is positive, zero, negative exactly when `d` is inside, on, outside any circle through the vertices; clockwise flips the sign | `0 < orient a b c` (or `≠ 0`, `< 0`) | `inCircle_pos_iff_sphere`, `inCircle_eq_zero_iff_sphere`, `inCircle_neg_iff_sphere`, `inCircle_pos_iff_of_cw` |
| Three distinct collinear points lie on no circle | `orient a b c = 0`, distinct | `not_exists_equidistant_of_collinear` |
| `inCircle` changes sign under a swap, is invariant under rotation and translation, and vanishes at the vertices | none | `inCircle_swap₁₂`, `inCircle_swap₂₃`, `inCircle_rotate`, `inCircle_add_vec`, `inCircle_self₁` |
| Exact integer versions: `sqDistI`, `dotI`, `inCircleI` | none; `0 < orientI a b c` for the sphere statements | `sqDist_toPoint2D`, `dist_lt_dist_iff_sqDistI`, `inCircle_toPoint2D`, `inCircleI_pos_iff`, `inCircleI_eq_zero_iff`, `inCircleI_neg_iff` |

### Lines

| Result | Assumptions | Theorem |
| --- | --- | --- |
| A point is on Mathlib's `line[ℝ, a, b]` exactly when `orient a b p = 0` | `a ≠ b` | `mem_line_iff_orient` |
| Two non-parallel lines meet exactly at `lineInter` | `cross (b - a) (d - c) ≠ 0` | `lineInter_mem_left`, `lineInter_mem_right`, `eq_lineInter`, `mem_line_inter_iff` |

### Exact rational constructions

Integer inputs give rational constructions. `QPoint` (rational coordinates) is embedded in the one
plane `Point2D` by `QPoint.toPoint2D`, and integer points in it by `IPoint.toQ`; every construction
returns the real construction on the embedded points.

| Result | Assumptions | Theorem |
| --- | --- | --- |
| The closest point of a segment is the clamped projection; `segSqDist` is the least squared distance to the segment | none (degenerate segments included) | `closestOnSeg_mem`, `dist_closestOnSeg_le`, `isLeast_segSqDist` |
| `orientQ`, `sqDistQ`, `dotQ`, `inCircleQ`, `lineMapQ` are the real ones on embedded points | none | `orient_toPoint2D_Q`, `sqDist_toPoint2D_Q`, `dot_toPoint2D_Q`, `inCircle_toPoint2D_Q`, `lineMap_toPoint2D_Q` |
| `lineInterQ` returns the unique common point of two non-parallel lines, `none` exactly for parallel or equal lines | none | `lineInterQ_spec`, `lineInterQ_eq_none_iff` |
| `lineClassQ` separates a unique intersection, parallel distinct lines (no common point) and equal lines | nondegenerate lines | `lineClassQ_unique`, `lineClassQ_parallel`, `lineClassQ_same` |
| Projection, closest point of a segment and point–segment squared distance, exactly | `a ≠ b` for the projection | `projLineQ_spec`, `closestOnSegQ_spec`, `segSqDistQ_spec`, `segSqDistQ_isLeast` |
| The circumcenter, exactly; `none` exactly for collinear points | none | `circumcenterQ_spec`, `circumcenterQ_eq_none_iff` |
| Rational affine maps, and their effect on orientation | none | `affineQ_toPoint2D`, `orientQ_affineQ` |

### Triangles

| Result | Theorem |
| --- | --- |
| The signed double area is the shoelace sum of the vertices | `Triangle.signedArea2_eq_cross_sum` |
| Nondegenerate means affinely independent, and not collinear | `Triangle.nondegenerate_iff_affineIndependent`, `Triangle.nondegenerate_iff_not_collinear` |
| Barycentric coordinates: the orientations against the edges sum to the area and weight the vertices to the point | `Triangle.orient_sum`, `Triangle.orient_smul_sum` |
| For a counterclockwise triangle, a point is in the closed triangle exactly when it is on the left of, or on, each edge | `Triangle.mem_toSet_iff_containsTest` |
| Two edges of a nondegenerate triangle meet only at their shared vertex | `Triangle.segment_inter_segment_eq` |
| Two segments from a common endpoint meet only there, unless one holds the other's far endpoint | `Triangle.segment_inter_segment_eq_of_not_mem` |
| Leaving a counterclockwise triangle, a segment reaches its boundary | `Triangle.exists_onEdge_mem_segment` |
| A segment with both ends outside a counterclockwise triangle that avoids two of its edges misses the triangle | `Triangle.disjoint_toSet_of_avoid` |
| For a counterclockwise triangle, a point is strictly inside, Mathlib's `interior` of the convex hull, exactly when every edge orientation is positive | `Triangle.mem_interior_toSet_iff` |
| ...on the boundary, Mathlib's `frontier`, exactly when it is in the triangle with some edge orientation zero | `Triangle.mem_frontier_toSet_iff` |
| ...which is being on one of the three edges | `Triangle.mem_frontier_toSet_iff_edges`, `Triangle.mem_segment_iff_of_isCCW` |

### Polygons

| Result | Theorem |
| --- | --- |
| A nondegenerate triangle is a simple polygon | `Triangle.isSimple_toPolygon` |
| The shoelace sum does not depend on translation or on the starting vertex | `RawPolygon.signedArea2_translate`, `RawPolygon.signedArea2_rotate` |
| For a triangle it is the orientation of the vertices | `Triangle.signedArea2_toPolygon` |
| Reversing the ring reverses its edges and negates the shoelace sum, so it swaps counterclockwise and clockwise | `RawPolygon.reverse_edge`, `RawPolygon.signedArea2_reverse`, `RawPolygon.isCCW_reverse_iff`, `RawPolygon.isCW_reverse_iff` |
| A ring is clockwise exactly when `∑ (x₂ - x₁) (y₂ + y₁)` is positive, counterclockwise exactly when it is negative | `RawPolygon.isCW_iff_sum_trapezoid_x`, `RawPolygon.isCCW_iff_sum_trapezoid_x` |

### Convex polygons and convex hulls

| Result | Assumptions | Theorem |
| --- | --- | --- |
| On the left of both edges at a strict left turn is the cone spanned by the edges | `0 < orient a h b` | `cone_of_orient_nonneg` |
| A point on the left of every edge of a ring turning left everywhere is in the convex hull of its vertices | `LocallyConvex`, `0 < n` | `RawPolygon.mem_convexHull_of_mem_halfPlanes` |
| For a convex polygon the half-plane intersection is Mathlib's `convexHull ℝ` of the vertices | `LocallyConvex`, `VerticesLeft`, `0 < n` | `RawPolygon.halfPlanes_eq_convexHull` |
| A set between the vertices and the half-planes has the vertices' convex hull | `LocallyConvex`, `0 < n` | `RawPolygon.convexHull_eq_of_subset_halfPlanes` |
| The exact certificate `checkHullI S H` (empty, single point, collinear segment, or convex polygon) is sound: `H`'s vertices are in `S` and `convexHull ℝ S = convexHull ℝ H`; in the polygon case `H` is a convex polygon whose half-plane region is that hull | `checkHullI S H = true` | `checkHullI_sound`, `checkHullI_sound_polygon` |
| Andrew's monotone chain (`monotoneChainI`), returned through the check (`convexHullI`), outputs only correct hulls | `convexHullI S = some H` | `convexHullI_sound` |
| **Completeness**: for every input, the monotone chain's output passes `checkHullI`; so `convexHullI` never fails, and the output has the input's convex hull with vertices from the input, without any run-time check | none | `monotoneChainI_valid`, `convexHullI_eq`, `convexHullI_complete`, `monotoneChainI_correct` |
| A ring turning strictly left everywhere, with every vertex on the left of or on every edge and pairwise distinct vertices, is strictly convex, hence simple and counterclockwise; distinctness is needed (the square twice around passes `checkHullI` and is not simple) | `LocallyConvex`, `VerticesLeft`, injective vertices | `strictlyConvex_of`, `StrictlyConvex.isSimple`, `StrictlyConvex.isCCW`, `signedArea2_eq_fan`, `Examples.Hull.squareTwice_not_simple` |
| The monotone chain's vertices are pairwise distinct; with at least three of them its ring is strictly convex, simple and counterclockwise | `3 ≤ (monotoneChainI S).length` for the polygon facts | `monotoneChainI_nodup`, `monotoneChainI_strictlyConvex`, `monotoneChainI_isSimple`, `monotoneChainI_isCCW` |
| The fan from vertex `0` is a triangulation certificate of a strictly convex ring, whose winding region is therefore the convex hull of its vertices; for the monotone chain's ring, the convex hull of the input | strictly convex, `3 ≤ n` | `isTriangulation_fan`, `sideCount_fan`, `mem_fan_of_mem_halfPlanes`, `region_eq_convexHull`, `region_monotoneChainI` |
| The monotone chain returns at least three vertices exactly when the input is not on one line; otherwise the hull is empty, a point or a segment | none | `three_le_monotoneChainI_iff` |
| For a strictly convex polygon, a hull point on an edge's line is on the edge; the boundary is Mathlib's `frontier` of the hull and the open region its `interior`; for the monotone chain's ring, of the input's convex hull | strictly convex, `3 ≤ n` | `mem_edge_of_orient_eq_zero`, `interior_halfPlane`, `interior_convexHull_eq`, `onBoundary_iff_mem_frontier`, `openRegion_eq_interior`, `onBoundary_monotoneChainI_iff`, `openRegion_monotoneChainI` |
| The stack invariant: strictly monotone, strict left turns, every pushed (and popped) point on the left of every chain edge | strictly increasing input | `popPush_spec`, `chainInv_halfChainI` |
| Sorting is a verified merge sort (`msortI`), duplicates removed in one pass (`dedupAdj`) | none | `msortI_perm`, `pairwise_msortI`, `mem_sortedPts`, `pairwise_sortedPts` |
| **Cost**: counting comparisons (`lexLe`, point equality, orientation tests) at unit cost, merge sort makes at most `n ⌈log₂ n⌉`, deduplication `n`, each chain `2 n` (each point pushed once, popped at most once); the whole monotone chain at most `n ⌈log₂ n⌉ + 5 n`. The run-time check of `convexHullI` is extra (`O(n h)`) and redundant (`convexHullI_eq`) | none | `msortCost_le`, `dedupCost_le`, `chainCost_le`, `monotoneChainCost_le` |
| The diameter: the brute-force farthest pair realises Mathlib's `Metric.diam`; the monotone chain's hull has the same diameter, so the farthest pair of hull vertices does too | `farthestPairI S = some (a, b)` | `farthestPairI_sound`, `diam_ptSet_eq`, `diam_ptSet_eq_zero`, `diam_ptSet_monotoneChainI`, `diameterViaHullI_sound` |
| Point location: against a certified hull, the exact `O(n)` test `leftOfAllI` decides membership in the convex hull of the input | `checkHullI S H = true`, `3 ≤ H.length` | `leftOfAllI_iff_mem_convexHull` |

The proof of the second row separates the point from the hull with Mathlib's
`geometric_hahn_banach_point_closed`, takes the vertex where the separating functional is least,
and finds the point in the cone at that vertex. Local convexity alone does not make a convex
polygon (a pentagram turns left everywhere), which is why the certificate also checks that every
input point, hence every vertex, is on the left of every edge. That `monotoneChainI` always passes
the check is proved (`monotoneChainI_valid`): the upper chain is the lower chain of the input
reflected through the origin, and the turns at the two junctions are strict unless all points are
collinear, when the output is the segment between the extremes. Its comparison count is at most `n ⌈log₂ n⌉ + 5 n` (`monotoneChainCost_le`).

### Voronoi cells, nearest neighbours and Delaunay triangles

| Result | Assumptions | Theorem |
| --- | --- | --- |
| A Voronoi cell is the intersection of the bisector half-planes; it is convex, closed and contains its site | none | `mem_voronoiCell_iff_halfPlanes`, `convex_voronoiCell`, `isClosed_voronoiCell`, `self_mem_voronoiCell` |
| The empty-circle (Delaunay) condition is the InCircle test against every site | `0 < orient a b c` | `emptyCircle_iff_inCircle_nonpos` |
| Voronoi–Delaunay duality: the circumcenter of an empty-circle triangle lies in the cells of its three vertices | `orient a b c ≠ 0` | `circumcenter_mem_voronoiCell` |
| Exact brute-force nearest neighbour: a nearest site, hence a Voronoi cell containing the query | `nearestI q S = some r` | `nearestI_sound`, `nearestI_eq_none_iff` |
| Exact brute-force closest pair over entries at two positions (duplicates give `0`) | `closestPairI S = some (a, b)` | `closestPairI_sound`, `closestPairI_eq_none_iff`, `mem_allPairs_iff` |
| Delaunay certificate: every certified triple is a counterclockwise triangle of sites with an empty circumcircle, whose circumcenter is in the three cells | `checkDelaunayI S ts = true` | `checkDelaunayI_sound`, `checkDelaunayI_voronoi`, `emptyCircleI_iff` |

| Farthest-point Voronoi cells: intersections of the far bisector half-planes, convex and closed; a site in the hull of other sites ties with one of them at every point of its cell; brute-force farthest site | none | `mem_farCell_iff_halfPlanes`, `convex_farCell`, `isClosed_farCell`, `farCell_tie_of_mem_convexHull`, `farthestI_sound` |
| `checkDelaunayI` is a local check only: the empty list passes, and so does any sublist | none | `checkDelaunayI_nil`, `checkDelaunayI_sublist` |

Cocircular sites are allowed (InCircle `= 0` passes), so a set can have several Delaunay
triangulations (`Examples/Voronoi.lean`: both diagonals of a square pass). The certificate does
not check that the triangles tile the convex hull.

### Exact covering radii through Voronoi cells

`VoronoiCover.lean`. For a convex polygon `K = conv A` (rational points, any order) and rational
sites `S`, `coverRadSqQ A S` clips `A` by the bisectors of each site against all sites (exact
half-plane clipping, `clipManyQ`) and takes the largest squared distance from a generator of a
cell piece to its site.

| Statement | Hypotheses | Names |
| --- | --- | --- |
| The bisector of `s` against `t` is a rational half-plane `0 ≤ orient` | none | `orient_bisectQ`, `mem_halfPlane_bisectQ` |
| The clipped piece of a site is the polygon cut by its Voronoi cell | none | `convexHull_cellPiece` |
| Every point of `K` is within `√(coverRadSqQ A S)` of a site | `S ≠ []` | `covers_coverRadSqQ` |
| Some point of `K` is at least that far from every site, so no smaller radius covers | `A ≠ []`, `S ≠ []` | `exists_far_coverRadSqQ`, `not_covers_of_lt`, `coverRadius_eq` |
| The general principle: convex pieces with generators within `R` of their sites cover; a generator in its site's cell attaining `R` is exact | none | `covers_of_pieces`, `exact_of_cells`, `not_coversSq_of_far` |

Coincident, boundary and outside sites are allowed. Examples (`Examples/VoronoiCover.lean`): the
unit square by one, two and four sites (`1/2`, `5/16`, `1/8`), three corner sites (`1`: the
farthest point is the free corner, not the Voronoi vertex).

### Interval arithmetic and branch and bound

`Interval/Arith.lean`, `Interval/BranchBound.lean`. Intervals have rational end points and every
operation is exact, so no outward rounding is needed.

| Statement | Hypotheses | Names |
| --- | --- | --- |
| Enclosure: `+`, `−`, `×` (four end-point products), tight square, constants | arguments enclosed | `Ival.add_mem`, `Ival.mul_mem`, `Ival.sq_mem` |
| Isotonicity: smaller arguments give smaller results | nonempty intervals | `Ival.mul_sub'`, `Ival.sq_sub'`, `IExpr.ieval_mono` |
| Fundamental theorem: the interval value of an expression on a box encloses every real value on it | the box encloses the point | `IExpr.ieval_mem` |
| The dependency problem: `x − x` on `[0, 1]` gives `[−1, 1]` | none | `IExpr.dependency_example` |
| `provePos`, `proveNonneg`: bisection up to depth `d`; `true` proves positivity on the box; a point with `e ≤ 0` makes it `false` at every depth | none | `provePos_sound`, `proveNonneg_sound`, `provePos_false_of_point` |
| Branch-and-bound lower bound and a point upper bound bracket the minimum | rational point in the box | `lowerBound_le`, `exists_le_upperAt`, `min_bracket` |

Completeness is not claimed: an expression touching zero is never proved positive.

### Extremal problems on finite configurations

`Extremal/Configuration.lean`, in any topological or metric space.

| Statement | Hypotheses | Names |
| --- | --- | --- |
| Scores of `k` points: relabelling, restriction, maps, larger regions | none | `isSpread_comp_perm`, `IsSpread.comp_embedding`, `IsSpread.of_succ`, `IsSpread.map`, `IsSpread.mono_set` |
| An optimal configuration exists | `k ≤ n`, compact nonempty region, continuous score | `exists_optimal`, `exists_optimal_sep` |
| The triple theory of `Maximin.lean` is `k = 3` | none | `isSpread3_iff`, `isSep_iff_isSpread` |
| Pigeonhole: `m < n` balls of radius `r` covering the region force separation `≤ 2r` | none | `IsSep.le_of_cover` |
| The optimal separation tends to zero in a compact region | compact | `IsSep.eventually_le` |
| Maximal packings cover; no `n + 1` points `δ`-separated gives a cover by `≤ n` balls | none | `IsSep.snoc`, `IsSep.cover_of_maximal`, `exists_cover_of_not_isSep` |
| Isometries keep separation; scaling by `c` scales it by `|c|` | none | `IsSep.isometry`, `IsSep.smul` |

`Extremal/Packing.lean` begins the equal-radius ball-packing layer. `IsBallPacking K r x`
requires nonnegative `r`, closed-ball containment, and disjoint open interiors; hence tangent
balls are allowed. `erodedRegion K r` is the set of centers whose closed `r`-ball is in `K`.
Its region monotonicity, radius antitonicity, and inclusion in `K` for `r ≥ 0` are proved.
In any pseudometric space, separation by `2r` implies disjoint open interiors. In real normed
additive groups, the converse also holds (including the degenerate radius-zero case), so packing
is equivalent to `IsSep (erodedRegion K r) (2 * r) x`. Restriction, relabeling, enlargement of
the region, radius reduction, positive-radius injectivity, and isometry equivariance are included.
For normed additive groups, erosion is closed when `K` is closed and compact when `K` is compact
and `r ≥ 0`; positive scalar dilation preserves a packing, scales its radius, and commutes with
erosion. Isometry equivalences transport both packings and erosions to image regions.

`Extremal/Packing/Compactness.lean` packages the existing `exists_optimal_sep` theorem as
`maxSeparation K n ...` for compact nonempty regions and `n ≥ 2`. It proves attainment,
nonnegativity, antitonicity in the number of points, monotonicity under compact region inclusion,
invariance under an isometry equivalence, and positivity whenever `K` contains `n` distinct
points in a `T0` pseudometric space.
In a real normed space, `maxSeparation_smul` proves that a positive dilation multiplies the
optimal minimum separation by the same factor. `exists_isSep_smul_iff` then characterizes
feasibility at any prescribed separation in a dilated region by comparison with that optimum.
For the computational plane's unit disk, `unitDiskMaxSeparation` and
`exists_circleInCirclePacking_iff_unitDiskMaxSeparation` give the equivalent threshold
`2 ≤ (R - 1) * Dₙ` for `R > 1`, where `Dₙ` is the attained maximum separation of `n` points
in the unit disk.
The theorem `exists_circleInCirclePacking_iff_unitDiskOptimalRadius` proves the exact threshold
`R(N) = 1 + 2 / Dₙ` for every `n ≥ 2`; positivity of `Dₙ` follows from an explicit family of
arbitrarily many distinct points in the disk.

`Extremal/Packing/AreaBound.lean` reuses Mathlib's two-dimensional Lebesgue volume formulas for
open and closed disks and proves that a boundary circle has area zero. Its finite additivity bound
shows that disjoint open disks contained in any set have total ENNReal area at most that set's
measure; no measurability assumption on the container is needed for this measure inequality.
`circleInCircle_area_bound` specializes it to `n` unit disks in a radius-`R` disk, giving the
measure inequality `n * π ≤ R² * π` in `ℝ≥0∞`; `sqrt_card_le_of_circleInCirclePacking`
cancels the positive factor and concludes `√n ≤ R` in the reals.
`Extremal/Packing/MomentBound.lean` proves both the ordered-pair and unordered-pair
second-moment identities in every real inner-product space. The unordered form sums each
`i < j` pair once and equals `n * ∑ ‖xᵢ‖² - ‖∑ xᵢ‖²`.
The same module proves the general separation/moment inequality
`n(n - 1)δ² / 2 ≤ n²ρ²`; its circle-in-circle specialization gives
`R ≥ 1 + √(2(n - 1)/n)` for `n ≥ 2`.

For compact closed regions with nonempty complement in a real normed space, `packingClearance`
is the minimum of boundary clearance and half the minimum center separation. For `n ≥ 2`,
`exists_optimal_ballPacking` proves that the largest feasible equal-ball radius is attained.
`feasiblePackingData` has a closed, compact set of radius-center pairs; compactness uses the
attained radius bound together with compactness of `K^n`. The `n = 0` case is feasible at every
nonnegative radius and has no finite maximum, while the `n = 1` case attains the maximum boundary
clearance. These statements require a closed region and nonempty complement; the positive-cardinality
maximum theorem also requires compactness and nonemptiness of the region.

For `n ≥ 2`, `ContainerScale.lean` connects this maximum radius to container dilation: if the
maximum radius in a compact closed shape is positive, unit balls fit in its dilation by `c > 0`
exactly when `1 ≤ c * maxPackingRadius`. The least such positive scale is attained at the reciprocal
maximum radius. `maxPackingRadius_antitone` proves that the maximum radius cannot increase as the
number of centers grows. The circle-in-circle threshold is characterized through
`unitDiskMaxSeparation`.
`unitDiskContainerScale_eq_circleInCircleOptimalRadius` now identifies the two attained
thresholds exactly: the reciprocal of the largest equal-ball radius in the unit disk is
`1 + 2 / Dₙ`, where `Dₙ` is the unit-disk maximum separation.
`unitDiskMaxPackingRadius_eq_maxSeparation_div_add_two` states the equivalent radius formula
directly: `maxPackingRadius = Dₙ / (Dₙ + 2)`.

`DiskGeometry.lean` proves that a closed ball of radius `r ≥ 0` centered at `x` lies in the
origin-centered closed ball of radius `R` exactly when `‖x‖ + r ≤ R`. The result applies in every
nontrivial real normed space.
The same module connects unit-ball packing in an origin-centered disk to the center constraints
`‖xᵢ‖ ≤ R - 1` and pairwise distance `≥ 2`; the empty configuration stays vacuous, while any
nonempty configuration forces `R ≥ 1`.

`CircleInCircleReduction.lean` characterizes feasibility through the attained maximum
separation of the unit disk and proves that this maximum is positive for `n ≥ 2`.
`AreaBound.lean` gives a finite area bound for arbitrary measurable or nonmeasurable containers
using outer measure. `IsBallPacking.area_bound` connects closed-ball containment and disjoint open
interiors directly to that bound; the circle-in-circle theorem derives `R ≥ √n` from it.
`MomentBound.lean` proves the ordered-pair second
moment identity and the general separation bound `R ≥ 1 + √(2(n - 1)/n)`.
`Certificate.lean` checks common-denominator integer witnesses without floating point and proves
`checkCirclePacking_sound`; positive, overlapping, and wrong-count examples are in
`Examples/Packing.lean`. The standard-library script
`scripts/convert_circle_packing_witness.py` converts rational point-list data into Lean input;
its registered-witness regressions are accepted by the Lean checker. Theorems
`exists_circleInCirclePacking_one_iff` through `exists_circleInCirclePacking_seven_iff` prove
the exact optima for one through seven disks, including attaining configurations.
`AngularOrder.lean` now bridges nonzero plane points to a positive-radius polar form through
Mathlib's complex argument, and identifies a quotient's argument with the oriented angle
difference. It also proves that the unoriented inner-product angle is the absolute value of that
argument difference. `RadialDistance.lean` proves both the unequal-radius maximum estimate and
the equal-radius chord formula in any real inner-product space. `AngularOrder.lean` gives a
cyclic ordering of finite directions and the resulting all-`N` packing bound. The implementation
reuses `IsSep` rather than duplicating it. See the
[planar packing research plan](docs/research/PLANAR_PACKING_PLAN.md) and the
[fixed circle-in-circle target ledger](docs/research/CIRCLE_IN_CIRCLE_TARGETS.md), plus the
[external certificate record](docs/research/CIRCLE_IN_CIRCLE_CERTIFICATE_DRAFTS.md), for the
audited foundations, external specification snapshot, and staged proof targets. The standalone
angular proof for the exact Leaps `RadicalLowerBound` statements at N=4,6,7 has passed the
official certificate ingestion checker on the fixed external snapshot. The document records the
reproducible installation and verification command. The Folkman–Graham induction proves the Oler
functional inequality for finite planar simplicial complexes, including disconnected complexes,
holes, and isolated faces. A general-position triangulation bridge identifies its area term with the
convex-hull measure. `oler_bound_in_disk` removes general position by perturbation and a limit,
including the empty, singleton, and two-point cases;
`oler_unit_circle_packing_bound` gives the Oler inequality for unit-circle centers.
`oler_unit_circle_packing_radius_gt_rational_threshold` proves strict rational container-radius
bounds for `n = 22,…,36`. Direct convex-hull perimeter and Euler identification for arbitrary
degenerate configurations remain open.

### One-dimensional searching and cost bounds

The first cost bounds of the library, in an explicit model: a search costs the number of key
comparisons it makes (`lowerBoundCost`, defined by the same recursion as `lowerBound`); index
arithmetic is free and comparisons are unit cost, so this is not bit complexity.

| Result | Assumptions | Theorem |
| --- | --- | --- |
| Binary search returns the first position not below the key | nondecreasing window | `lowerBound_spec` |
| ...with at most `⌊log₂ len⌋ + 1` comparisons | none | `lowerBoundCost_le` |
| Two searches count the entries in `[x₁, x₂]`, with at most `2 (⌊log₂ n⌋ + 1)` comparisons | nondecreasing | `rangeCount_eq_card`, `rangeCountCost_le` |

### Transformations, duality and a reduction

| Result | Assumptions | Theorem |
| --- | --- | --- |
| A linear map multiplies orientations by its determinant; a reflection reverses them | none | `orient_linMap`, `orient_reflectX` |
| Rotations keep orientations, squared distances and InCircle; scaling by `k` multiplies InCircle by `k ^ 4` | none | `orient_rotation`, `sqDist_rotation`, `inCircle_rotation`, `inCircle_scale`, `inCircle_eq_sqDist_orient` |
| Point–line duality keeps incidence and above/below, and is an involution | none | `dual_aboveBy`, `dual_above_iff`, `dual_incident_iff`, `dualPoint_dualLine` |
| Lifted to the parabola, three increasing reals turn left: `orient (lift x) (lift y) (lift z) = (y - x)(z - x)(z - y)` | `x < y < z` for the sign | `orient_lift`, `orient_lift_pos` |
| The lifted points of a strictly increasing sequence, in order, form a convex polygon whose region is their convex hull, so a hull algorithm listing vertices counterclockwise sorts | strictly increasing, `3 ≤ n` | `liftRing_locallyConvex`, `liftRing_verticesLeft`, `liftRing_halfPlanes_eq_convexHull` |

The last row is the classical reduction from sorting to convex hulls; the `Ω(n log n)` lower bound
for sorting in the algebraic decision tree model is not formalised.

### Interval trees

| Result | Assumptions | Theorem |
| --- | --- | --- |
| A centered interval tree built from a list satisfies its invariant and holds exactly the input | nonempty intervals | `IvTree.inv_build`, `IvTree.elems_build` |
| A stabbing query reports exactly the stored intervals containing the point | the invariant | `IvTree.mem_query_iff`, `IvTree.mem_query_build` |

The `O(log n + k)` query bound (median centres, sorted node lists) is not formalised.

### k-d trees

| Result | Assumptions | Theorem |
| --- | --- | --- |
| A 2-d tree built from a list satisfies its invariant and holds exactly the input | none | `KdTree.inv_build`, `KdTree.elems_build` |
| Orthogonal range reporting returns exactly the stored points in the rectangle (empty and degenerate rectangles included) | the invariant | `KdTree.mem_rangeQuery_iff`, `KdTree.mem_rangeQuery_build` |

Median splits and the `O(√n + k)` bound are not formalised.

### A greedy algorithm

| Result | Assumptions | Theorem |
| --- | --- | --- |
| Greedy interval stabbing (sort by right end, take the right end of each interval the last point misses) meets every interval | nonempty intervals | `greedyStab_stabs`, `stabPass_stabs` |
| ...with the fewest points: the chosen intervals are pairwise disjoint, so every stabbing set is at least as large | none | `stabPass_disjoint`, `greedyStab_optimal` |

### Winding numbers and regions

| Result | Theorem |
| --- | --- |
| Horizontal edges, and edges whose line passes through `p`, do not count | `edgeContribution_of_horizontal`, `edgeContribution_of_orient_eq_zero` |
| Edges at, above, below, or left of `p` do not count | `edgeContribution_of_below`, `edgeContribution_of_above`, `edgeContribution_of_right` |
| Upward and downward crossings count with opposite signs, and reversing an edge negates its count | `edgeContribution_of_up`, `edgeContribution_of_down`, `edgeContribution_swap` |
| The winding number does not depend on the starting vertex or on translation | `RawPolygon.windingNumber_rotate`, `RawPolygon.windingNumber_translate` |
| Reversing the ring negates it | `RawPolygon.windingNumber_reverse` |
| It vanishes below, above, or to the right of every vertex | `RawPolygon.windingNumber_eq_zero_of_below`, `_of_above`, `_of_right` |
| The regions do not depend on the starting vertex or the direction | `RawPolygon.region_rotate`, `RawPolygon.region_reverse`, `RawPolygon.openRegion_rotate`, `RawPolygon.openRegion_reverse` |
| Vertices and edge interiors are on the boundary; a point on one edge of a simple polygon is on no nonadjacent edge | `RawPolygon.onBoundary_vertex`, `RawPolygon.onBoundary_of_mem_relInterior`, `SimplePolygon.not_mem_edge_of_nonadjacent` |
| Off the boundary the winding number is locally constant, so continuous | `RawPolygon.windingNumber_eventually_eq`, `RawPolygon.continuousAt_windingNumber` |
| It is constant on preconnected sets avoiding the boundary | `RawPolygon.windingNumber_eq_of_isPreconnected` |
| The boundary and the closed region are closed; the open region is open | `RawPolygon.isClosed_onBoundary`, `RawPolygon.isClosed_region`, `RawPolygon.isOpen_openRegion`, `SimplePolygon.isOpen_toOpenRegion` |
| Near a point on one edge only, the winding number is a constant plus that edge's contribution, so it goes up by one from right to left across the edge | `RawPolygon.windingNumber_eventually_eq_add_edge`, `RawPolygon.IsSimple.exists_sides` |

An edge's contribution is not locally constant by itself: where the ray from
`p` runs through a vertex, moving `p` up or down hands the count from one edge
at that vertex to the other. Near a point `p` off the edge from `a` to `b`,
the contribution at `q` is `(atOrBelow q a - atOrBelow q b) * crossRight p a b`
(`edgeContribution_eventually_eq`), where `crossRight p a b` depends on `p`
only. Summed around the ring and regrouped by vertices, each vertex off the
ray's height stays on the same side of `q` as of `p`, and each vertex at the
ray's height drops out, because both edges at it cross to the right exactly
when it lies to the right of `p`.

The first end-to-end check of the region semantics: for a nondegenerate
triangle as a simple polygon, the winding region is the closed triangle and
the open winding region is its interior.

| Result | Theorem |
| --- | --- |
| `p ∈ (T.toSimplePolygon h).toRegion ↔ p ∈ T.toSet` | `Triangle.mem_toRegion_iff`, `Triangle.toRegion_eq` |
| `p ∈ (T.toSimplePolygon h).toOpenRegion ↔ p ∈ interior T.toSet` | `Triangle.mem_toOpenRegion_iff`, `Triangle.toOpenRegion_eq` |
| Off the boundary of a counterclockwise triangle, the winding number is nonzero exactly at the points strictly inside | `Triangle.winding3_ne_zero_iff` |

The proof splits on which vertices lie at or below the ray's height. If all
or none do, no edge counts. Otherwise a rotation of the triangle puts a vertex
alone on its side at `a`, the two edges at `a` are the only ones that can
count, and the y-coordinate of the barycentric formula,
`o_bc (a.y - p.y) + o_ca (b.y - p.y) + o_ab (c.y - p.y) = 0`, decides each
case. A clockwise triangle is handled through its reverse.

For general simple polygons, that `toRegion` is the closure of `toOpenRegion`
and `toOpenRegion` the interior of `toRegion` is the topological half of the
Jordan curve theorem for polygons. The first is proved, through ear clipping,
for simple polygons winding `0` or `1` times (`IsSimple.closure_openRegion`);
the second, and the two components, are not. The winding-number half is
proved (next section).

### Buffers

| Statement | Assumptions | Lean |
|---|---|---|
| The buffer of a union is the union of the buffers; two buffers in a row are one by the sum of the distances | distances not negative for the second | `buffer_iUnion`, `buffer_buffer` |
| The buffer of a closed set is closed, and convex if the set is | `0 ≤ r` | `isClosed_buffer`, `convex_buffer` |
| A point is in the buffer of a segment when its squared distance to it is at most `r²` | `0 ≤ r` | `mem_buffer_segment` |
| A closed set grows only from its boundary | `0 ≤ r` | `buffer_eq_union_frontier` |
| The buffer of a polygon is the polygon together with the buffers of its edges | `0 ≤ r`; the ring may cross itself | `RawPolygon.mem_buffer_region` |
| The boundary of a simple polygon is its ring | simple | `RawPolygon.IsSimple.frontier_region` |
| For a negative distance: a point is left when it is in the polygon and at least `r` away from every edge | simple, `0 < r` | `RawPolygon.IsSimple.mem_erode_region` |
| Shrinking and growing again gives at most the region back, growing and shrinking at least; two steps are one by the sum | distances not negative for the last | `buffer_erode_subset`, `subset_erode_buffer`, `erode_erode` |
| The same with holes, for the edges of all rings | `0 ≤ r`; the rings belong to the region (assumed, not derived from `Valid`) | `PolygonWithHoles.mem_buffer_region` |
| A chord between points of a circle at most `2 h` apart in direction keeps the distance `r cos h` from the centre | `h < π / 2` | `mem_convexHull_sector` |
| The buffer made with a regular `n`-gon lies between the round buffers by `r cos (π / n)` and by `r`; the first cannot be improved | `3 ≤ n`, `0 ≤ r` | `buffer_subset_polyBuffer`, `polyBuffer_subset_buffer`, `midpoint_not_mem_roundPolygon` |
| What is missing is at most `r π² / (2 n²)`, and at most `ε` from `n ≥ π √(r / (2 ε))` on | `0 ≤ r`, `0 < ε` | `arc_error_le`, `arc_error_le_of_steps` |
| A circle drawn with `n` points has the area `n / 2 · r² · sin (2 π / n)`, less than `π r²`; more points give more area | `0 < r`; `2 ≤ m < n` for the comparison | `signedArea_circleRing`, `signedArea_circleRing_lt`, `signedArea_circleRing_strictMono` |
| The missing area is at most `2 π³ r² / (3 n²)` and tends to zero | `0 < n`; `0 < r` for the limit | `circle_area_sub_le`, `tendsto_signedArea_circleRing` |
| At a corner whose number of pieces is rounded, with `m` aimed at for a quarter turn, at most `9 π² r / (128 m²)` | `0 ≤ r`, `0 < m` | `arc_piece_lt`, `corner_error_le` |

### Overlays

For any combination of union, intersection, difference and complement of domains (`RegionExpr`), as sets of
points, and how directed edges are joined into rings.

| Statement | Assumptions | Lean |
|---|---|---|
| The boundary of the result lies on the edges of the input | none | `RegionExpr.frontier_toSet_subset` |
| A connected piece that meets no edge lies entirely inside or entirely outside | none | `RegionExpr.subset_or_disjoint` |
| One integer point of the piece decides which, exactly | the point is in the piece | `RegionExpr.subset_iff_memI` |
| Of the boundary of `A`, the intersection keeps what is inside `B`, the union and the difference what is outside | points not on the boundary of `B` | `mem_frontier_inter_iff`, `mem_frontier_union_iff`, `mem_frontier_sdiff_iff` |
| So a connected piece of the boundary of `A` stays or goes as a whole | it does not meet the boundary of `B` | `frontier_piece_inter`, `frontier_piece_union`, `frontier_piece_sdiff` |
| Near a point inside an edge, a polygon is the half-plane on the left of the edge | simple, counterclockwise | `RawPolygon.IsSimple.eventually_mem_region_iff` |
| Edges lying on each other, travelled in the same direction: the point stays for the intersection and the union, and goes for the difference | both simple and counterclockwise; the point is inside both edges | `RawPolygon.shared_same` |
| Travelled in opposite directions: it goes for the union and stays for the difference; the intersection has no area there | the same | `RawPolygon.shared_opposite` |
| With holes the region is on the left of every edge, so the same rules hold | simple rings, outer counterclockwise, holes clockwise; the point is on no other ring | `PolygonWithHoles.leftOf_outer`, `PolygonWithHoles.leftOf_hole`, `leftOf_same`, `leftOf_opposite` |
| Near a point whose boundary consists of rays, each sector is inside or outside as a whole, and as many rays depart as arrive | finitely many rays, sorted by angle | `sector_subset_or_disjoint`, `card_depart_eq_card_arrive` |
| Directed edges can be joined into rings, each used once, exactly when as many arrive as depart at every point | none | `exists_next_edge`, `card_eq_of_next_edge`, `exists_rings` |
| The winding numbers and the areas of the rings add up to those of the edges | the same | `exists_rings_windingNumber`, `exists_rings_signedArea2` |
| **The boundary segments of a region can be joined into rings, each used once** | finitely many segments that meet only at their ends, cover the boundary, and have the inside on their left and the outside on their right | `card_arrive_eq_card_depart`, `exists_rings_of_boundary` |
| Finitely many segments, which may cross, touch and lie on each other, can be cut into pieces that meet only at their ends | none | `exists_arrangement` |
| Each side of a piece is entirely inside or entirely outside, and as many of the pieces with the inside only on the left arrive as depart | the boundary of the set lies on the segments | `Arrangement.leftIn_or_leftOut`, `Arrangement.card_arrive_eq_card_depart` |
| So these pieces can be joined into rings, each used once | the same | `exists_rings_of_frontier_subset` |
| **The result of an overlay is described by rings: their winding numbers add up to one inside and to zero outside** | the result is bounded; points not on the edges of the input | `RegionExpr.exists_rings` |
| Unions of polygons with holes are bounded, and so are their unions, intersections and differences | none | `RegionExpr.isBounded_domain`, `RegionExpr.isBounded_union`, `RegionExpr.isBounded_inter`, `RegionExpr.isBounded_diff` |

### Point in polygon by counting crossings

The test of Hao et al. (2018), which counts the edges to the left of the point over all rings together. The
conditions are those of the package `point-in-polygon-hao`, over the real numbers.

| Statement | Assumptions | Lean |
|---|---|---|
| It reports the boundary exactly when the point is on an edge | none | `haoHit_iff`, `RawPolygon.exists_haoHit_iff` |
| The number of crossings is odd exactly when the winding number is | the point is not on the ring | `RawPolygon.odd_haoCount_iff` |
| Odd means inside | simple ring, or valid polygon with holes, in any direction; the point is on no ring | `RawPolygon.IsSimple.odd_haoCount_iff`, `PolygonWithHoles.odd_haoCount_iff` |
| With the boundary counted as inside, the answer is the closed region | valid polygon with holes | `PolygonWithHoles.mem_region_iff_hao` |

### Simplifying a ring without self-crossings

Douglas–Peucker on a closed ring, started at its first vertex.

| Statement | Assumptions | Lean |
|---|---|---|
| Every point of a chord is within the tolerance of the run of edges it replaces | the dropped points are within the tolerance of the chord | `Simplify.exists_edge_near` |
| The simplified ring is simple | edges that are not neighbours are more than twice the tolerance apart; four vertices or more, three or more left | `Simplify.isSimple_simplifyRing` |
| Such a positive tolerance exists | simple polygon with four vertices or more | `RawPolygon.IsSimple.exists_simplify_isSimple` |
| Without the condition the result can cross itself | tolerance `1`, five vertices | `Examples.simplify_not_isSimple` |

### Winding numbers of simple polygons

| Result | Assumptions | Theorem |
| --- | --- | --- |
| The winding number integrated over a square containing the ring is half the shoelace sum | none | `RawPolygon.signedArea2_eq_integral` |
| The two sums of the centroid formula are six times the integrals of `x` and `y` counted with the winding number | none | `RawPolygon.momentX_eq_integral`, `RawPolygon.momentY_eq_integral` |
| So the centre of mass times the area is the integral of the position | shoelace sum not `0` | `RawPolygon.centreOfMass_x_mul`, `RawPolygon.centreOfMass_y_mul` |
| It moves along with the polygon, and for a triangle it is the mean of the vertices | shoelace sum not `0` | `RawPolygon.centreOfMass_translate`, `RawPolygon.centreOfMass_triangle` |
| With holes: the sums are taken ring by ring and added; the centre of mass times the area is the integral of the position | area not `0` | `PolygonWithHoles.centreOfMass_x_mul`, `PolygonWithHoles.centreOfMass_y_mul` |
| The winding numbers of all rings add up to one inside the region and to zero outside | valid, outer ring counterclockwise, holes clockwise; off the rings | `PolygonWithHoles.windingSum_eq_ite` |
| If it is nonnegative off the boundary, so is the shoelace sum | none | `RawPolygon.signedArea2_nonneg_of_windingNumber_nonneg` |
| The vertices are not all on one line; some edge is not horizontal; some edge's line misses any given point off the boundary | simple | `IsSimple.not_forall_orient_eq_zero`, `IsSimple.exists_edge_y_ne`, `IsSimple.exists_orient_ne_zero` |
| The reverse of a simple polygon is simple | simple | `IsSimple.reverse` |
| Off the boundary the winding number is `0` or `1` everywhere, or `0` or `-1` everywhere; so at most `1` in absolute value | simple | `IsSimple.windingNumber_cases`, `IsSimple.abs_windingNumber_le_one` |
| A counterclockwise simple polygon winds `0` or `1` times | simple, `IsCCW` | `IsSimple.windsZeroOrOne_of_isCCW`, `SimplePolygon.windsZeroOrOne_of_isCCW` |
| A clockwise simple polygon winds `0` or `-1` times | simple, `IsCW` | `IsSimple.windingNumber_eq_zero_or_neg_one_of_isCW` |
| Conversely, a simple polygon winding `0` or `1` times is counterclockwise | simple, `WindsZeroOrOne` | `IsSimple.isCCW_of_windsZeroOrOne`, `IsSimple.isCCW_iff_windsZeroOrOne` |
| A simple polygon is counterclockwise or clockwise: its shoelace sum is not `0` | simple | `IsSimple.isCCW_or_isCW`, `IsSimple.signedArea2_ne_zero`, `SimplePolygon.isCCW_or_isCW`, `SimplePolygon.signedArea2_ne_zero` |
| The local picture: one value `L`, `0` or `1`, on the left of every edge and in the small sectors at the vertices, `L - 1` on the right, every point off the boundary seeing one of the two, and `WindsZeroOrOne` exactly when `L = 1` | simple | `IsSimple.exists_side_values` |

This is the winding-number half of the Jordan curve theorem for polygons, and
the proof is about segments only, not general curves. Beside every edge, on
its left, a thin open triangle (`thinLeft`), and around every vertex, on the
left of its two edges, a small sector (`leftSector`), avoid the boundary when
small, so the winding number is constant on each. A thin triangle reaches
into the sectors at both ends of its edge and consecutive edges share a
sector, so the winding number takes one value `L` on the left of every edge
(`IsSimple.exists_left_value`), and, applied to the reversed ring, one value
`R` on the right. A straight path from a point off the boundary, aimed inside
an edge and away from the lines through the vertices, first meets the
boundary inside an edge, from one side, without crossing it
(`IsSimple.exists_approach`), so every point off the boundary winds `L` or
`R` times. Across a non-horizontal edge `L = R + 1`, and far to the right the
winding number is `0`; so `{L, R}` is `{1, 0}` or `{0, -1}`. Which one is
the sign of the shoelace sum, because the winding number integrates to half
of it.

The last two rows are proved with ear clipping (see [Ear
clipping](#ear-clipping)), not from the integral: a simple polygon winding `0`
or `1` times is cut into at least one counterclockwise triangle, and the
triangles' signed areas add up to the polygon's.
`WindsZeroOrOne.signedArea2_nonneg` alone gives only the nonstrict
inequality.

### Ears

The theorems of this section take an ear as given; that one exists is the Two
Ears Theorem (next section).

| Result | Assumptions | Theorem |
| --- | --- | --- |
| Every vertex is convex, reflex or locally degenerate; reflex and degenerate vertices are not ears | none | `convex_or_reflex_or_locallyDegenerate`, `not_isEar_of_reflexVertex`, `not_isEar_of_locallyDegenerate` |
| The diagonal of an ear meets the boundary only at its ends | simple, `4 ≤ n` | `IsEar.earDiagonal_relInterior_inter_boundary` |
| ...edge by edge: edges away from the ear miss the ear triangle, and the edges just before and after meet the diagonal only at its ends | simple, `4 ≤ n` | `IsEar.disjoint_edge_earDiagonal`, `IsEar.edge_prev_prev_inter_earDiagonal`, `IsEar.earDiagonal_inter_edge_next` |
| Removing a vertex leaves one vertex fewer | none | `removeEar_n` |
| Edge sums split along the vertex: the smaller ring's, less the diagonal, plus the two removed edges | `2 ≤ n` | `sum_edges_removeEar` |
| The shoelace sum is the smaller ring's plus the ear triangle's | `2 ≤ n` | `signedArea2_removeEar` |
| The winding number at every point is the smaller ring's plus the ear triangle's | `2 ≤ n` | `windingNumber_removeEar` |
| Cutting an ear off a simple polygon leaves a simple polygon | simple, `4 ≤ n` | `IsEar.isSimple_removeEar`, `SimplePolygon.removeEar` |
| The closed region is the smaller ring's together with the ear triangle | convex vertex, and the ear triangle in the region | `region_removeEar`, `SimplePolygon.toRegion_removeEar` |
| The interior of the ear triangle avoids the boundary | simple, `4 ≤ n` | `IsEar.not_onBoundary_of_mem_interior` |
| Next to the ear the winding number goes up by one into the ear triangle | simple | `IsEar.exists_sides` |
| On the interior of the ear triangle the winding number is `1` | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.windingNumber_eq_one` |
| The interior of the ear triangle is in the open region, the closed ear triangle and the diagonal in the closed region | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.interior_earTriangle_subset_openRegion`, `IsEar.earTriangle_subset_region`, `IsEar.earDiagonal_subset_region`, `SimplePolygon.earTriangle_subset_toRegion` |
| The closed region is the smaller polygon's together with the ear triangle | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.region_removeEar`, `SimplePolygon.toRegion_eq_removeEar_union` |
| The smaller polygon's open region misses the interior of the ear triangle | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.disjoint_openRegion_removeEar`, `SimplePolygon.disjoint_toOpenRegion_removeEar` |
| The smaller polygon again winds `0` or `1` times | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.windsZeroOrOne_removeEar`, `SimplePolygon.windsZeroOrOne_removeEar` |
| All of the above for a counterclockwise polygon, with `IsCCW` in place of `WindsZeroOrOne` | simple, `4 ≤ n`, `IsCCW` | `IsEar.earTriangle_subset_region_of_isCCW`, `IsEar.interior_earTriangle_subset_openRegion_of_isCCW`, `IsEar.region_removeEar_of_isCCW`, `IsEar.disjoint_openRegion_removeEar_of_isCCW`, `IsEar.windsZeroOrOne_removeEar_of_isCCW`, `SimplePolygon.toRegion_eq_removeEar_union_of_isCCW`, `SimplePolygon.disjoint_toOpenRegion_removeEar_of_isCCW` |

The ear test excludes other vertices from the closed ear triangle, not only
from its interior. With only the interior excluded, a vertex could sit on the
diagonal, and cutting the ear would leave a ring that touches itself: in the
L-shaped hexagon the corner at the origin is convex, but the inner corner lies
on its diagonal (`Examples.ell_not_isEar_zero`).

`removeEar` relabels the ring so that the ear comes last, a `Relabel` that
changes nothing geometric (simplicity, edge sums, boundary and region are all
kept), and drops the last vertex. The kept edges are the old edges other than
the ear's two, and the last edge is the diagonal (`dropLast_edge_of_ne_last`,
`dropLast_edge_last`). Simplicity then splits into old edges against old
edges, which the polygon's simplicity covers, and the diagonal against old
edges, which the diagonal theorem covers.

The edge sums split because only three edges change: `prev → i` and
`i → next` go, `prev → next` comes, and the ear triangle's edges are exactly
the two that go and the diagonal reversed. The region identity follows from
the winding identity: off the ear triangle its winding number is `0`, and the
boundaries differ only by the ear triangle's edges.

Whether the ear triangle lies inside the polygon is settled by the winding
number on its interior, which is constant there: the interior is convex and
avoids the boundary. Just across one of the ear's own edges, from outside the
triangle to inside, the winding number goes up by one. That leaves `1`
(inside) or `0` (outside), and nothing local decides between them. Traversed
clockwise, the L-shaped hexagon is simple and its inner corner passes the ear
test, but that ear triangle is the notch, outside the polygon
(`Examples.ellCW_isEar_two`, `Examples.ellCW_earTriangle_not_subset_region`).
So some global fact is needed, and the one used is `WindsZeroOrOne`: off its
boundary the polygon winds `0` or `1` times. The low-level theorems take it as
a hypothesis; every counterclockwise simple polygon satisfies it
(`IsSimple.windsZeroOrOne_of_isCCW`, previous section), and the `_of_isCCW`
versions take `IsCCW` instead. The clockwise L fails it
(`Examples.ellCW_not_windsZeroOrOne`). `IsEar` is a local test whose meaning
depends on the direction of traversal; only for counterclockwise polygons does
it mean what its name says. Given `WindsZeroOrOne`, the value is `1`, so

```
IsEar P i  (P simple, n ≥ 4, IsCCW P, or WindsZeroOrOne P)
  → P.removeEar i simple, with n - 1 vertices
  → P.region = (P.removeEar i).region ∪ (P.earTriangle i).toSet
  → (P.removeEar i).openRegion misses interior (P.earTriangle i).toSet
  → WindsZeroOrOne (P.removeEar i)
```

are all proved, the last because the smaller polygon winds `1 - 1 = 0` times
there.

### Diagonals and two ears

| Result | Assumptions | Theorem |
| --- | --- | --- |
| The winding numbers of the two chains on either side of a closing segment add up to the ring's | `k ≤ n` | `windingNumber_chain_add` |
| The chain cut off by a diagonal is simple | simple | `IsDiagonal.isSimple_chain` |
| Both sides of a diagonal wind `0` or `1` times, their open regions lie in the polygon's, and are disjoint | simple, `WindsZeroOrOne` | `IsDiagonal.windsZeroOrOne_chain`, `IsDiagonal.openRegion_chain_subset`, `IsDiagonal.disjoint_openRegion_chain` |
| Some vertex is convex: the one with the largest `x`, and among those the largest `y` | simple, `WindsZeroOrOne` | `IsSimple.exists_convexVertex` |
| The diagonal of an ear is a diagonal | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.openSegment_subset_openRegion`, `IsEar.isDiagonal` |
| A convex vertex that is not an ear starts a diagonal | simple, `4 ≤ n`, `WindsZeroOrOne` | `ConvexVertex.exists_isDiagonal` |
| There is a diagonal | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsSimple.exists_diagonal` |
| Strictly inside the chain cut off by a diagonal there is an ear | simple, `WindsZeroOrOne` | `IsDiagonal.exists_ear` |
| There is an ear | simple, `4 ≤ n`, `WindsZeroOrOne` or `IsCCW` | `IsSimple.exists_ear`, `IsSimple.exists_ear_of_isCCW`, `SimplePolygon.exists_ear`, `SimplePolygon.exists_ear_of_isCCW` |
| Two Ears: two different ears whose open triangles are disjoint | simple, `4 ≤ n`, `WindsZeroOrOne` or `IsCCW` | `IsSimple.exists_two_nonoverlapping_ears`, `IsSimple.exists_two_nonoverlapping_ears_of_isCCW`, `IsSimple.exists_two_ears`, and the `SimplePolygon` versions |
| An ear chosen without a policy, to cut | simple, `4 ≤ n`, `WindsZeroOrOne` | `SimplePolygon.someEar`, `SimplePolygon.isEar_someEar` |

This is Meisters' Two Ears Theorem for the ear test of this library, which
keeps other vertices out of the closed ear triangle. No general position is
assumed: consecutive collinear vertices, vertices on a candidate diagonal and
many vertices going straight on are all allowed, and the theorem needs no
hypothesis beyond simplicity, at least four vertices, and `WindsZeroOrOne`
(or `IsCCW`). Before the proof, a brute-force search over all simple
counterclockwise polygons with vertices on small integer grids (up to nine
vertices on the 3×3 grid, six on the 4×4 grid, collinear configurations
included) found none without two ears with disjoint open triangles. Where
collinearity matters in the proof:

- a vertex that goes straight on is never an ear, and the extreme vertex used
  as the first convex vertex cannot go straight on, because both its
  neighbours lie on the same side of it;
- the diagonal from a convex non-ear vertex goes to the vertex in its closed
  ear triangle farthest from the line through its neighbours, which may lie
  on that line, that is on the ear's diagonal; the argument below does not
  care;
- a chain of two steps cut off by a diagonal is a nondegenerate triangle
  because it is simple, and nothing but its corners can be in it.

The primary theorems assume `WindsZeroOrOne` rather than `IsCCW`, because
that is what the recursion carries: cutting an ear keeps it
(`IsEar.windsZeroOrOne_removeEar`), and so does cutting along a diagonal
(`IsDiagonal.windsZeroOrOne_chain`).

The proof:

1. The vertex with the largest `x`, and among those the largest `y`, turns
   left. Going straight on would put one neighbour beyond it; turning right
   would make the sector on the left of the boundary there, where the
   winding number is `1`, reach to the right of every vertex, where it is
   `0`.
2. At a convex vertex `v` with neighbours `u` and `w`: if `v` is an ear, the
   segment `u w` is a diagonal, since it avoids the boundary and borders the
   interior of the ear triangle, where the winding number is `1`. If not,
   take the vertex `z` in the closed triangle `u v w`, other than these
   three, farthest from the line `u w`. For a point `x` inside the segment
   `v z`, the parallel to `u w` between `z` and `x` cuts off a small triangle
   at `v` that holds no other vertex. An edge through `x` would have to enter
   and leave it through its side on the parallel, the other two sides lying
   on the edges at `v`, and a segment cannot do that
   (`Triangle.disjoint_toSet_of_avoid`). Near `v` the segment is in the
   sector on the left, so it runs where the winding number is `1`.
3. A diagonal splits the polygon into two chains. Across the diagonal both
   sides see the polygon's winding number `1`, and each chain's winding
   number steps by one across its closing edge; since the two add up to the
   polygon's, each chain has left value `1`, so winds `0` or `1` times. A
   point in the open region of one side and on the boundary of the polygon
   would lie on an edge of the other side, and just to the left of that edge
   both sides would wind once, the polygon twice. Points in both open
   regions would likewise wind twice.
4. A diagonal of the chain cut off by a diagonal, taken on its side away
   from the closing segment, is a diagonal of the polygon cutting off fewer
   steps. By strong induction on the number of steps, a chain of two steps
   is reached, and its middle vertex is an ear. A diagonal and its other
   side give two ears, inside the two disjoint open regions.

No polygon split into new `RawPolygon` index ranges is needed beyond
`chain`, whose vertices are `vertex (next^[m] i)`; the base case `n = 4` is
not special.

### Ear clipping

`RawPolygon.earClip` is defined on every ring, by recursion on the number of
vertices, and terminates on every ring: cutting an ear drops one vertex
(`removeEar_n`). The ear it cuts is chosen without a policy
(`Classical.choose`); with four vertices or more and no ear it stops with no
triangles. For a simple polygon winding `0` or `1` times there is always an ear
and the recursion runs down to a triangle:

| Result | Assumptions | Theorem |
| --- | --- | --- |
| With four vertices or more, `earClip` cuts some ear and goes on with the smaller ring; with three it returns the triangle | `4 ≤ n` and an ear; `n = 3` | `exists_earClip_eq_cons`, `earClip_of_n_eq_three` |
| A simple ring of three vertices winding `0` or `1` times is a counterclockwise triangle | simple, `WindsZeroOrOne`, `n = 3` | `eq_earTriangle_toPolygon`, `IsSimple.isCCW_earTriangle_of_n_eq_three` |
| The smaller polygon's open region lies in the polygon's | simple, `4 ≤ n`, `WindsZeroOrOne` | `IsEar.windingNumber_removeEar_eq_zero`, `IsEar.openRegion_removeEar_subset` |
| There are `n - 2` triangles | simple, `WindsZeroOrOne` | `IsSimple.length_earClip` |
| Each is counterclockwise | simple, `WindsZeroOrOne` | `IsSimple.isCCW_of_mem_earClip` |
| Their signed areas add up to the polygon's | simple, `WindsZeroOrOne` | `IsSimple.sum_signedArea2_earClip` |
| The closed triangles cover the closed region exactly | simple, `WindsZeroOrOne` | `IsSimple.mem_region_iff_earClip` |
| Their interiors lie in the open region and pairwise do not overlap | simple, `WindsZeroOrOne` | `IsSimple.interior_subset_openRegion_of_mem_earClip`, `IsSimple.pairwise_disjoint_earClip` |
| The corners of the triangles are vertices of the ring | none | `mem_range_of_mem_earClip` |
| The closed region is the closure of the open region | simple, `WindsZeroOrOne` | `IsSimple.closure_openRegion` |
| The same for a `SimplePolygon`, and for any simple polygon after `orientCCW`, which keeps its regions | simple | `SimplePolygon.length_earClip` and the rest, `SimplePolygon.isCCW_orientCCW`, `SimplePolygon.toRegion_orientCCW`, `SimplePolygon.mem_toRegion_iff_earClip_orientCCW` |

All of these are proved together by strong induction on the number of vertices
(`IsSimple.earClip_spec`). The step uses the facts of [Ears](#ears) for the
ear cut: the region splits into the smaller ring's and the ear triangle, the
ear triangle's interior lies in the open region and misses the smaller ring's
open region, and the smaller ring is again simple and winds `0` or `1` times.
The one new fact is that the smaller ring's open region lies in the
polygon's: off its boundary, the smaller ring winds `0` times around the
points of the ear triangle, so its open region misses the closed ear
triangle, where the two winding numbers differ.

The closure statement is part of the topological half of the polygonal Jordan
theorem: each closed triangle is the closure of its interior, which lies in
the open region.

### Checking a triangulation

An external triangulator (Earcut or any other) returns triangles as triples of
vertex indices. `IsTriangulation P ts` checks such a list `ts` against `P` in
two parts: every triangle turns left (a sign test on coordinates), and the
directed sides of the triangles cancel in pairs except for the polygon's
edges (a condition on indices alone, decided by `decide`). Neither part
mentions the regions, yet for a simple polygon they determine them:

| Result | Assumptions | Theorem |
| --- | --- | --- |
| A sum over directed edges, of a function changing sign with the direction, is the same over the triangles' sides as over the polygon's edges | `IsTriangulation` | `IsTriangulation.sum_sides_eq` |
| Away from boundary edges, side counts in both directions agree; on a boundary edge, the forward count exceeds the reverse count by one | `IsTriangulation`; `3 ≤ n` for a boundary edge | `IsTriangulation.sideCount_eq_of_no_edge`, `IsTriangulation.sideCount_eq_reverse_add_one` |
| Every polygon boundary edge occurs as a directed side of some certified triangle | `IsTriangulation`, `3 ≤ n` | `IsTriangulation.exists_triangle_side_of_edge` |
| Every accepted triangle has three distinct vertices, and a certificate for a polygon with at least three vertices is nonempty | `IsTriangulation`; `3 ≤ n` for nonemptiness | `IsTriangulation.idxTriangle_vertices_ne`, `IsTriangulation.nonempty` |
| Summing side counts over all vertex pairs gives three times the triangle count; summing edge counts gives the polygon's vertex count | none | `sideCount_sum_eq_three_mul_length`, `edgeCount_sum_eq_n` |
| Every polygon vertex occurs in a certified triangle, and each certified triangle has positive signed double area; their total signed double area is positive | `IsTriangulation`; `3 ≤ n` for total area | `IsTriangulation.exists_triangle_at_vertex`, `IsTriangulation.signedArea2_pos`, `IsTriangulation.sum_signedArea2_pos` |
| Positive side counts identify exactly the triangle sides that occur; internal sides occur in both directions, and count differences equal the boundary-edge difference | `IsTriangulation` for balance | `edgeCount_pos_iff`, `sideCount_pos_iff`, `IsTriangulation.sideCount_pos_iff_reverse_pos_of_no_edge`, `IsTriangulation.sideCount_difference_eq_edgeCount_difference`, `IsTriangulation.exists_opposite_triangle_side` |
| For a simple polygon, the certificate's triangles describe exactly its region, each triangle and every polygon vertex lie in that region | simple | `IsTriangulation.region_eq_setOf`, `IsTriangulation.triangle_subset_region`, `IsTriangulation.vertex_mem_region`, `IsTriangulation.range_vertex_subset_region` |
| The polygon's signed area is the sum of the certified triangles' signed areas | `IsTriangulation` | `IsTriangulation.signedArea_eq_sum` |
| The triangles' winding numbers and signed areas add up to the polygon's | `IsTriangulation` | `IsTriangulation.windingNumber_eq_sum`, `IsTriangulation.signedArea2_eq_sum` |
| Off the lines through two vertices, a dense open set, the winding number counts the triangles around the point | `IsTriangulation` | `dense_offLines`, `isOpen_offLines`, `IsTriangulation.windingNumber_eq_count` |
| The polygon is counterclockwise | `IsTriangulation`, `3 ≤ n` | `IsTriangulation.polygon_isCCW` |
| The triangles' interiors pairwise do not overlap | `IsTriangulation`, simple | `IsTriangulation.pairwise_disjoint` |
| The closed triangles cover the closed region exactly | `IsTriangulation`, simple | `IsTriangulation.mem_region_iff` |
| The check survives relabelling, and adding the ear triangle at the last vertex | `Relabel`; an ear at the last vertex | `IsTriangulation.relabel`, `isTriangulation_cons_dropLast` |
| Complete: ear clipping's triangles, as indices, pass, `n - 2` of them | simple, `WindsZeroOrOne` | `IsSimple.exists_isTriangulation`, `SimplePolygon.exists_isTriangulation_orientCCW` |
| Some list passes exactly when the polygon is counterclockwise | simple | `IsSimple.exists_isTriangulation_iff` |

The internal sides cancel because each is crossed once in each direction, so
in any edge sum of an antisymmetric function they drop out; the winding
number and the shoelace sum are such sums. Off the lines through two
vertices, a counterclockwise triangle winds once around the points inside it
and not at all around the others, so there the polygon's winding number,
which is at most `1` for a simple polygon, is the number of triangles around
the point. Two overlapping interiors would share such a point and count `2`.
The open region minus the lines is covered, so its closure, the closed
region, is too; and each triangle's interior, minus the lines, is in the
open region, so the closed triangle is in the closed region.

Completeness follows ear clipping step by step. Each step moves the ear to
the last vertex, a relabelling the check survives, then adds the ear triangle
at the last vertex to a list for the ring without it; the sides of the ear
triangle cancel the two ear edges and the diagonal, the one edge of the
smaller ring that is not an edge of the polygon.

The polygon itself must be known simple, which the check does not decide.
That every list that passes has `n - 2` triangles is not proved yet; ear
clipping's has.

### Exact integer coordinates

`LeanComputationalGeometry/Exact.lean`, `ExactPolygon.lean` and
`ExactEarClip.lean` add a computable layer on `Int` coordinates (`IPoint`,
`ISegment`, `ITriangle`, `List IPoint`) for export to Rust with lean-rs, linked
to the real plane solely by `IPoint.toPoint2D` and `toRawPolygon`:

| Result | Assumptions | Theorem |
| --- | --- | --- |
| `orientI` is `orient` on cast points | none | `orient_toPoint2D` |
| `crossTestI`, `intersectTestI` and `onSegI` decide proper intersection, segment intersection and segment membership | none | `properlyIntersect_iff_crossTestI`, `intersects_iff_intersectTestI`, `onSegI_iff` |
| `ITriangle.isCCW`, `containsTest` and `strictContainsTest` decide orientation, closed membership and interior membership | `isCCW` for membership | `ITriangle.isCCW_iff`, `ITriangle.mem_toSet_iff`, `ITriangle.mem_interior_toSet_iff` |
| `signedArea2I`, `windingNumberI`, `onBoundaryI` and `inRegionI` agree with `RawPolygon`'s shoelace sum, winding number, boundary and closed region | none | `signedArea2_toRawPolygon`, `windingNumber_toRawPolygon`, `onBoundary_toRawPolygon`, `region_toRawPolygon` |
| `isSimpleI` decides `RawPolygon.IsSimple` | none | `isSimpleI_iff` |
| `checkTriangulationI` certifies a `RawPolygon.IsTriangulation` | `checkTriangulationI ps ts = true` | `checkTriangulationI_sound` |
| Any triangulation returned by `earClipI` passes `checkTriangulationI`; together with `isSimpleI`, its triangles cover `(toRawPolygon ps).region` with pairwise disjoint interiors | `earClipI ps = some ts`; `isSimpleI ps = true` for region coverage | `earClipI_sound`, `earClipI_region_and_disjoint` |
| `isEarAtI` decides `RawPolygon.IsEar` on the ring's polygon; `findEarI` finds an ear whenever there is one | `3 ≤ n` | `isEarAtI_iff`, `findEarI_isSome` |
| Removing a list entry (`List.eraseIdx`) is `removeEar` up to a relabelling | none | `RawPolygon.relabelEraseIdx` |
| Complete: on a simple counterclockwise ring `earClipI` returns `n - 2` triangles; on a simple ring it succeeds exactly when the ring is counterclockwise | `isSimpleI ps = true`, `0 < signedArea2I ps` | `earClipI_complete`, `earClipI_isSome_iff` |

### Examples

`LeanComputationalGeometry/Examples/Basic.lean` runs concrete coordinates
through the segment and triangle theorems: crossing diagonals, a corner where
two edges only touch, overlapping collinear segments, disjoint parallel
segments, a point in and a point out of a triangle, and the unit square's
shoelace sum. `LeanComputationalGeometry/Examples/Polygons.lean` checks a
point inside, outside and on the boundary of a triangle, the unit square and
a concave L-shaped hexagon (including a point in the notch, with winding
number `0`), and shows the reversed square winding `-1` around its centre
with the same region. `LeanComputationalGeometry/Examples/Ears.lean` proves
the square and the L simple, finds two ears of the square and one of the L,
shows a reflex corner and a convex corner with a vertex on its diagonal not to
be ears, and cuts ears off: the results are simple, with signed double areas
`1` and `4`, and the winding numbers change by the ear's.
`LeanComputationalGeometry/Examples/EarRegion.lean` proves that the square and
the L wind `0` or `1` times, both by direct computation and from their signed
areas through the general theorem, applies the region theorems to their ears
from simplicity and orientation alone, and gives the clockwise L as a simple
polygon with an ear outside it, winding `0` or `-1` times.
`LeanComputationalGeometry/Examples/TwoEars.lean` proves a convex pentagon, a
square with extra vertices in the middle of two sides (two vertices going
straight on), and a comb with three teeth and three reflex vertices simple
and counterclockwise, and gets two ears with disjoint open triangles for
them and for the square and the L from the general theorem; for the square
(corners `0` and `2`) and the comb (two tooth tips) the two ears are also
exhibited by hand. `LeanComputationalGeometry/Examples/EarClip.lean` cuts the
square into two triangles of total signed double area `2` and the comb into
seven covering its region without overlapping, shows that the clockwise L does
not wind `0` or `1` times and cuts it into four triangles after `orientCCW`,
and shows `earClip` stopping at once, with no triangles, on four collinear
points. `LeanComputationalGeometry/Examples/Certificate.lean` checks index
triangulations: the square cut along either diagonal, and the comb cut into
its four tooth tips and a fan of three triangles from the origin through its
three collinear vertices; two wrong lists for the square, one with
overlapping triangles and one repeating a triangle, are rejected by `decide`;
the side-count totals and balance in both directions, region equality,
triangle and vertex inclusion, and area additivity are also exercised; the L
has a list of four that passes, and the clockwise L none.
`LeanComputationalGeometry/Examples/Exact.lean` runs the `Int`-coordinate layer
by `decide` on segments, triangles, the square, the L, the collinear-side
hexagon, the comb, a self-crossing bowtie and a foldback ring, lifting
`isSimpleI` and `earClipI` to real simplicity and region-covering
triangulations.

### On LeanGeospatial's shoelace

LeanGeospatial already has a small shoelace of its own (`cross`,
`signedArea2`, `polygonArea`, and the shoelace area of a rectangle). This
library implements signed area independently, because computing geometry is
its job and not LeanGeospatial's, and it does not depend on LeanGeospatial.
LeanGeospatial may later use this library as the canonical implementation;
that refactor is not part of this release, and the sibling libraries'
dependencies stay as they are until this API is stable.

## Trust boundary

Lean checks that every theorem follows from the definitions above and from
Mathlib. It does not check:

- that the definitions match what a particular GIS or graphics library
  computes. They follow the textbook definitions, stated over the reals;
- floating-point behaviour. The tests are propositions about real numbers,
  not executable code; robustness of a floating-point implementation of
  `orient` is outside the scope;
- external data: a ring that a file claims is simple is a `RawPolygon` until
  `IsSimple` is proved for it.

The `Int`-coordinate layer in `LeanComputationalGeometry/Exact.lean`,
`ExactPolygon.lean` and `ExactEarClip.lean` is compiled to Rust by lean-rs (see
[docs/LEAN_RS.md](docs/LEAN_RS.md)); the real-valued definitions are not. Why
lean-rs cannot export the real-valued definitions (they are over `ℝ`, or choose
by `Classical.choice`), and which theorems describe the exported integer
functions, is in [docs/LEAN_RS.md](docs/LEAN_RS.md).

`Extremal/HeilbronnHull.lean` combines hull triangulation (`2n - h - 2` triangles, bounding `H(n) ≤ 1/(2n - h - 2)`) with quadratic L1-perimeter and hexagonal-norm ear bounds (`8/h²` in the unit square, `9/(2h²)` in the unit triangle). `Extremal/HeilbronnCubic.lean` formalizes the sharper cubic ear bound `32/h³` for strictly convex `h`-gons in the unit square via L1-normalized edge direction determinants (`∑ dirDet V i ≤ 4` from `y`-unimodality and upper/lower diamond telescoping, together with three-variable AM–GM), independently implementing the argument of S. Trela (*The smallest vertex triangle in a fixed polygon*, arXiv:2611.33233, Theorem 1.1; no code copied) and connecting it to `HeilbronnHull` to certify all 27 unit-square Heilbronn upper bounds `H(9) .. H(35)` (`square_upper_cubic_9` .. `square_upper_cubic_35` and `square_radical_upper_cubic_9` .. `square_radical_upper_cubic_35`, compatible with Leaps in Bounds via `research/LeapsHeilbronnCompatCheck.lean`). All theorems are proved with AI assistance under direction of `yuiseki` and pinned in `Axioms.lean`.

## Space, the sphere and higher dimensions

Space, the sphere and ℝⁿ have their own ledger, `docs/COVERAGE_SPACE.md`. In short:

- `Foundation.lean`: `PointN n = EuclideanSpace ℝ (Fin n)`; `orient` and `orient3d` are
  `orientN 2` and `orientN 3`.
- `Space3D/`: `orient3d` (= coplanarity, affine independence), planes and half-spaces,
  tetrahedra and barycentric coordinates, InSphere with its circumsphere meaning, exact
  ray–triangle intersection (Möller–Trumbore), AABBs in any dimension, a sound triangle
  separation filter, the Kuhn split of the cube; integer / rational versions with cast theorems.
- `Sphere/`: spherical orientation, arcs and their antipodal degeneracy, the gnomonic projection
  as a bijection of the open hemisphere onto the plane that keeps orientation signs and maps
  arcs onto segments, so arc intersection and spherical hulls in a hemisphere reduce to planar
  ones; spherical Voronoi cells as chordal ones; radial and stereographic projections; and no
  continuous map of the sphere onto the plane.
- `SpatialIndex/`: `d`-dimensional Morton order (bijection, prefixes = cells = code intervals,
  locality counterexamples), `2^d`-tree cells, point-region trees and `d`-dimensional k-d trees
  with sound and complete box queries. The 2-D tile quadtree, Morton and Hilbert orders are
  LeanGeodesy's; the joint check proves `Geodesy.Tiles.morton z x y = mortonD 2 z ![x, y]`.

## Roadmap

| Step | Status |
| --- | --- |
| orientation | done |
| segment intersection | done, every case |
| triangle predicates | done: closed, strict interior, boundary |
| signed area | done: translation, rotation, reversal |
| winding / region semantics | done: winding numbers, boundary, closed and open regions, the triangle case end to end |
| ear predicate | done |
| ear removal | done |
| winding topology | done: local constancy off the boundary, constancy on preconnected sets, open and closed regions, the step across an edge |
| polygonal Jordan / winding orientation | done: a simple polygon is counterclockwise exactly when it winds `0` or `1` times; every simple polygon is counterclockwise or clockwise |
| ear local correctness | complete for simple counterclockwise polygons: simplicity, signed area, winding number, region identity, disjoint interiors |
| Two Ears Theorem | done: two ears with disjoint open triangles, collinear vertices allowed |
| ear existence | done |
| well-founded ear clipping | done: `earClip`, total, terminating on every ring |
| `n - 2` triangles | done |
| triangulation correctness | done: counterclockwise triangles covering the closed region, interiors pairwise disjoint and in the open region, areas adding up |
| a simple polygon has a nonzero shoelace sum, so is counterclockwise or clockwise | done, through ear clipping |
| triangle corners are input vertices | done |
| a certificate checker for external triangulations | done: `IsTriangulation`, sound for simple polygons |
| completeness of the checker | done: ear clipping's output passes, `n - 2` triangles |
| exact integer layer for lean-rs | done: predicates, simplicity (`isSimpleI`), ear clipping (`earClipI`), certificate checker (`checkTriangulationI`) |
| completeness of `earClipI` | done: `n - 2` triangles on every simple counterclockwise ring (`earClipI_complete`) |
| `n - 2` for every accepted list | open (see `docs/COVERAGE.md`) |
| polygons with holes | semantics, validity, exact point-in-polygon-with-holes and MultiPolygon tests, RFC 7946 orientation (`Polygon/Holes.lean`); triangulation of holes later |
| clipping | half-plane clipping and convex polygon intersection, exact in `ℚ` (`Clip.lean`); Boolean combinations classified pointwise (`RegionExpr.memI_iff`); cutting any ring by half-planes, with winding numbers and areas (`ClipRing.lean`), and segments by rectangles (`ClipSegment.lean`); non-convex overlay later |
| exact segment intersection | point or overlap segment in `ℚ`, every case (`segInterQ_toSet`) |
| hull vertices = extreme points | done (`extremePoints_monotoneChainI`) |
| DCEL | combinatorial, with a validity checker (`DCEL.lean`) |
| Delaunay | duality both ways (`emptyCircle_iff_voronoi`), brute-force construction (`mem_delaunayBruteI_iff`); tiling and fast construction later |
| convex hull | monotone chain proved sound and complete (`monotoneChainI_correct`), `n ⌈log₂ n⌉ + 5 n` comparisons (`monotoneChainCost_le`) |

The Jordan curve theorem for general continuous curves is not attempted, nor
most of the topological half of the polygonal one (two components, the open
region the interior of the closed one); that the closed region is the
closure of the open region is proved (`IsSimple.closure_openRegion`).

Ear clipping has its shape:

```
SimplePolygon P, n ≥ 4
    ↓  choose an ear i (IsEar)
triangle P.earTriangle i  +  smaller SimplePolygon P.removeEar i, n - 1 vertices
    ↓  recursion on n (earClip)
n - 2 triangles
```

with the signed area and the winding number of `P` the sums of the two
parts', the region of `P` their union, and the interiors disjoint. The
property every step needs, winding `0` or `1` times, carries through the
recursion (`IsEar.windsZeroOrOne_removeEar`), and a clockwise input is
reversed first (`SimplePolygon.orientCCW`).

For ear clipping the goal was, for a simple polygon as input and triangles as
output, theorems that

- the output triangles are built from input vertices
  (`mem_range_of_mem_earClip`);
- their interiors do not overlap (`IsSimple.pairwise_disjoint_earClip`);
- together they cover the polygon's region exactly
  (`IsSimple.mem_region_iff_earClip`);
- there are `n - 2` of them (`IsSimple.length_earClip`);
- the algorithm terminates (`earClip` is a total function).

The target is the classical algorithm's correctness. Mapbox Earcut's
specifics (z-order hashing, hole elimination, fallbacks for invalid input)
are out of scope at this stage.

The winding number is the common ground of two ways of drawing a polygon:

```
SimplePolygon
    │
    ├── winding number / nonzero rule
    │      → stencil fill (Gint-style rendering)
    │
    └── ear clipping
           → triangle mesh (Earcut-style rendering)
```

A stencil-buffer fill colours a pixel by its winding number; a triangle mesh
colours it by the triangle containing it. Both are correct when they agree
with `SimplePolygon.toRegion`, which is what this library is building toward.
This is motivation only: no rendering code is a dependency or is ported.

A certificate verifier is the parallel goal, now in place
(`IsTriangulation`, see [Checking a triangulation](#checking-a-triangulation)):
an external triangulator (Earcut or any other) produces candidate triangle
indices, and a check proved sound and complete in Lean decides whether they form a valid
triangulation of the input. A fast
implementation then need not be reimplemented in Lean for its output to be
trusted, which is where this meets practical GIS and graphics.

## Build

```
lake exe cache get
lake build
```

Lean `v4.35.0`, Mathlib `v4.35.0`, the same as LeanGeodesy and LeanGeospatial.
`lake build` must finish with no errors and no warnings.

`scripts/joint_check.sh` checks that the three libraries import together on
one plane. With the three repositories side by side:

```
scripts/joint_check.sh ../LeanGeodesy ../LeanGeospatial . /tmp/joint
```

## Axioms and proofs

`LeanComputationalGeometry/Axioms.lean` pins the main theorems to Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`, which come in
through Mathlib's real numbers) with `#guard_msgs`, so adding an axiom or
leaving a proof unfinished makes `lake build` fail. CI also rejects any
`sorry`, `admit` or `axiom` in the sources, checks that the library does not
import its examples, and runs the joint check against the sibling libraries.

## Repository layout

| File | Contents |
| --- | --- |
| `LeanComputationalGeometry/Point.lean` | `Point2D`, coordinates |
| `LeanComputationalGeometry/Orientation.lean` | `cross`, `orient`, determinant, collinearity, affine independence |
| `LeanComputationalGeometry/Segment.lean` | segments, intersection notions and tests, their correctness |
| `LeanComputationalGeometry/SegmentDistance.lean` | the closest point of a segment, point–segment distance |
| `LeanComputationalGeometry/Buffer.lean` | the points at most `r` away from a region; the buffer of a polygon |
| `LeanComputationalGeometry/BufferArc.lean` | the error of a buffer whose arcs are replaced by chords |
| `LeanComputationalGeometry/CircleRing.lean` | the area of a circle drawn with `n` points |
| `LeanComputationalGeometry/BooleanAreas.lean` | areas of union, intersection, difference and symmetric difference; swapped axes |
| `LeanComputationalGeometry/PointInPolygonHao.lean` | point in polygon by counting crossings |
| `LeanComputationalGeometry/Overlay.lean` | where the boundary of a union, intersection or difference lies |
| `LeanComputationalGeometry/OverlayShared.lean` | overlays of polygons that share a piece of an edge |
| `LeanComputationalGeometry/Sectors.lean` | sectors around a point; as many boundary rays depart as arrive |
| `LeanComputationalGeometry/OverlayRings.lean` | the boundary segments of a region can be joined into rings |
| `LeanComputationalGeometry/Arrangement.lean` | cutting segments where they meet; the kept pieces form rings |
| `LeanComputationalGeometry/ArrangementWinding.lean` | the rings of an overlay describe its result |
| `LeanComputationalGeometry/RingAssembly.lean` | joining directed edges into rings |
| `LeanComputationalGeometry/BufferNegative.lean` | buffers with a negative distance |
| `LeanComputationalGeometry/CloseAlongRect.lean` | Closing the inside chains of a cut ring along the edge of a convex set: any two ways differ by whole turns around all of the inside (`Chains.exists_turns`), one point decides, and the area tells the turns (`totalArea2_eq`) |
| `LeanComputationalGeometry/ClipSegment.lean` | Liang–Barsky: the parameters left are exactly those of the points in the rectangle |
| `LeanComputationalGeometry/ClipRing.lean` | Sutherland–Hodgman for any ring, convex or not: winding numbers kept on one side and zero on the other, independent of the order of the cuts, areas of the two sides add up; a self-crossing ring with a piece larger than the whole |
| `LeanComputationalGeometry/Simplify.lean` | Douglas–Peucker: one pass gives the points of every tolerance (`mem_kept_iff_lt_level`), nested results, every dropped point within the tolerance of its chord |
| `LeanComputationalGeometry/SimplifySimple.lean` | when simplifying a ring keeps it simple |
| `LeanComputationalGeometry/Sweep.lean` | plane sweep: segments that meet are neighbours just before they do |
| `LeanComputationalGeometry/GridWalk.lean` | a segment meets at most Δi + Δj + 1 cells of a grid |
| `LeanComputationalGeometry/ExactRational.lean` | exact rational points and constructions, embedded in `Point2D` |
| `LeanComputationalGeometry/Perturbation.lean` | symbolic perturbation of the orientation test |
| `LeanComputationalGeometry/Line.lean` | lines as Mathlib affine spans, membership by orientation, intersection of two lines |
| `LeanComputationalGeometry/Distance.lean` | dot product, squared distance, projection onto a line |
| `LeanComputationalGeometry/Circle.lean` | circumcenter, circles through three points, the InCircle determinant and its meaning |
| `LeanComputationalGeometry/ExactCircle.lean` | exact `sqDistI`, `dotI`, `inCircleI` |
| `LeanComputationalGeometry/Triangle.lean` | triangles, signed area, barycentric coordinates, membership |
| `LeanComputationalGeometry/TriangleCrossing.lean` | how a segment can meet a triangle |
| `LeanComputationalGeometry/Polygon/Basic.lean` | raw rings, reversal, simple polygons |
| `LeanComputationalGeometry/Polygon/SignedArea.lean` | the shoelace sum, ring orientation and reversal |
| `LeanComputationalGeometry/Polygon/Winding.lean` | edge crossing contributions and winding numbers |
| `LeanComputationalGeometry/Polygon/Region.lean` | boundary, closed and open regions, `SimplePolygon.toRegion` |
| `LeanComputationalGeometry/Polygon/TriangleRegion.lean` | a triangle's winding region is the closed triangle |
| `LeanComputationalGeometry/Polygon/Ear.lean` | ear triangles and diagonals, convex and reflex vertices, `IsEar`, the diagonal of an ear |
| `LeanComputationalGeometry/Polygon/RemoveEar.lean` | relabelling, `removeEar`, the area, winding and region splits, simplicity |
| `LeanComputationalGeometry/Polygon/WindingTopology.lean` | local constancy of the winding number, open and closed regions, the step across an edge |
| `LeanComputationalGeometry/Polygon/EarRegion.lean` | the ear triangle inside the polygon, the region split, disjoint interiors, given `WindsZeroOrOne` |
| `LeanComputationalGeometry/Polygon/WindingArea.lean` | the winding number integrates to half the shoelace sum |
| `LeanComputationalGeometry/Polygon/Centroid.lean` | the centre of mass of a polygon |
| `LeanComputationalGeometry/Polygon/CentroidHoles.lean` | the centre of mass of a polygon with holes |
| `LeanComputationalGeometry/Polygon/Bounded.lean` | polygons are bounded |
| `LeanComputationalGeometry/Polygon/Jordan.lean` | simple polygons wind `0` or `±1` times; `WindsZeroOrOne` from `IsCCW`; the ear theorems for counterclockwise polygons |
| `LeanComputationalGeometry/Polygon/EraseVertex.lean` | removing a list entry is cutting off a vertex, up to relabelling |
| `LeanComputationalGeometry/Polygon/ConvexBoundary.lean` | boundary and interior of a strictly convex polygon as frontier and interior of its hull |
| `LeanComputationalGeometry/Polygon/ConvexRegion.lean` | the fan certificate; the region of a strictly convex polygon is its convex hull |
| `LeanComputationalGeometry/Polygon/StrictConvex.lean` | strictly convex rings are simple and counterclockwise |
| `LeanComputationalGeometry/Polygon/Convex.lean` | convex polygons: local convexity, half-planes, the polygon as the convex hull of its vertices |
| `LeanComputationalGeometry/Polygon/Diagonal.lean` | chains, diagonals, the winding numbers, simplicity and open regions of the two sides of a diagonal |
| `LeanComputationalGeometry/Polygon/TwoEars.lean` | a convex vertex, a diagonal, ear existence, the Two Ears Theorem |
| `LeanComputationalGeometry/Polygon/EarClip.lean` | `earClip` and its correctness; every simple polygon counterclockwise or clockwise; `orientCCW`; the closed region as the closure of the open one |
| `LeanComputationalGeometry/Polygon/Certificate.lean` | `IsTriangulation`, a check of index triangulations, its soundness and completeness |
| `LeanComputationalGeometry/Exact.lean` | exact `Int` points and segments (`orientI`, `crossTestI`, `intersectTestI`, `onSegI`), proved equal to the real tests |
| `LeanComputationalGeometry/ExactPolygon.lean` | exact `Int` triangles, polygon area, winding, boundary, region, and `checkTriangulationI` |
| `LeanComputationalGeometry/ExactEarClip.lean` | decidable simplicity (`isSimpleI`) and executable ear clipping (`earClipI`), with soundness and region-coverage theorems |
| `LeanComputationalGeometry/ExactDiameter.lean` | the diameter of a point set: brute force and through the hull |
| `LeanComputationalGeometry/ExactHull.lean` | exact convex hull certificate `checkHullI`, Andrew's monotone chain, `convexHullI` |
| `LeanComputationalGeometry/Voronoi.lean` | Voronoi cells, nearest sites, empty circles, Voronoi–Delaunay duality |
| `LeanComputationalGeometry/FarthestVoronoi.lean` | farthest-point Voronoi cells, farthest site |
| `LeanComputationalGeometry/ExactVoronoi.lean` | exact nearest neighbour, closest pair, Delaunay certificate |
| `LeanComputationalGeometry/VoronoiCover.lean` | exact covering radius of a convex polygon by sites, through clipped Voronoi cells |
| `LeanComputationalGeometry/Interval/Arith.lean` | exact rational interval arithmetic and interval evaluation of expressions |
| `LeanComputationalGeometry/Interval/BranchBound.lean` | verified bisection and branch and bound |
| `LeanComputationalGeometry/Extremal/Configuration.lean` | scores of `k` points, separation, packing against covering |
| `LeanComputationalGeometry/Extremal/HeilbronnCubic.lean` | cubic `32/h³` convex-polygon ear bound (`sum_dirDet_le_four`, `exists_small_ear_cubic`), hull connection, and 27 unit-square Heilbronn upper bounds (`N = 9..35`) |
| `research/LeapsHeilbronnCompatCheck.lean` | pinned external Heilbronn statement compatibility check, run in Leaps in Bounds' environment |
| `LeanComputationalGeometry/Extremal/Packing/Basic.lean` | equal-radius ball packing and erosion definitions |
| `LeanComputationalGeometry/Extremal/Packing/SimplicialComplex.lean` | finite planar simplicial complexes with closed faces, geometric intersections, realization, area sum and Euler characteristic |
| `LeanComputationalGeometry/Extremal/Packing/Compactness.lean` | maximum separation for compact regions |
| `LeanComputationalGeometry/Extremal/Packing/Certificate.lean` | exact rational circle-packing checker and soundness |
| `LeanComputationalGeometry/Extremal/Packing/AngularOrder.lean` | norm-preserving complex bridge and nonzero polar form |
| `LeanComputationalGeometry/Extremal/Packing/RegularPolygon.lean` | regular polygon vertices, norm, and exact minimum pairwise distance |
| `LeanComputationalGeometry/Extremal/Packing/LeapsInBounds.lean` | fixed-snapshot Leaps statement mirror; exact plain lower/upper bounds for `n = 1..7` and Radical bounds for `n = 4,6,7` |
| `research/LeapsInBoundsCompatCheck.lean` | pinned external statement compatibility check, run in Leaps' v4.36.0 environment |
| `scripts/convert_circle_packing_witness.py` | rational external point-list to Lean certificate conversion |
| `docs/research/PLANAR_PACKING_PLAN.md` | audit and dependency-ordered plan for general planar packing foundations |
| `docs/research/CIRCLE_IN_CIRCLE_TARGETS.md` | fixed Leaps in Bounds specification and circle-in-circle literature ledger |
| `docs/research/CIRCLE_IN_CIRCLE_CERTIFICATE_DRAFTS.md` | N=4,6,7 lower-bound certificate records and the fixed-snapshot ingestion procedure |
| `LeanComputationalGeometry/KdTree.lean` | 2-d trees and orthogonal range reporting |
| `LeanComputationalGeometry/IntervalTree.lean` | centered interval trees and stabbing queries |
| `LeanComputationalGeometry/GreedyStab.lean` | greedy interval stabbing, sound and optimal |
| `LeanComputationalGeometry/Search.lean` | binary search and one-dimensional range counting, with comparison-count bounds |
| `LeanComputationalGeometry/Transform.lean` | linear maps, rotations and scaling against the predicates; point–line duality; the parabola lifting reduction |
| `LeanComputationalGeometry/ExactEarClipComplete.lean` | completeness of `earClipI`: `n - 2` triangles on every simple counterclockwise ring |
| `LeanComputationalGeometry/Examples/Basic.lean` | worked examples: segments, triangles, signed area |
| `LeanComputationalGeometry/Examples/Polygons.lean` | worked examples: inside, outside and boundary points of three polygons |
| `LeanComputationalGeometry/Examples/Centroid.lean` | the centre of mass is not the mean of the vertices |
| `LeanComputationalGeometry/Examples/CentroidHoles.lean` | a square with a hole near one side |
| `LeanComputationalGeometry/Examples/Buffer.lean` | the corners of a buffer are round; errors for a distance of `1000` |
| `LeanComputationalGeometry/Examples/Overlay.lean` | one point decides a piece of an edge |
| `LeanComputationalGeometry/Examples/OverlayShared.lean` | two areas with a common border |
| `LeanComputationalGeometry/Examples/Sectors.lean` | the two sectors of a half-plane |
| `LeanComputationalGeometry/Examples/OverlayRings.lean` | every counterclockwise simple polygon meets the conditions |
| `LeanComputationalGeometry/Examples/Arrangement.lean` | two squares with a common side |
| `LeanComputationalGeometry/Examples/CircleRing.lean` | a circle of six points; the direction of a square |
| `LeanComputationalGeometry/Examples/SimplifyCrossing.lean` | a simple polygon whose simplification crosses itself |
| `LeanComputationalGeometry/Examples/Sweep.lean` | two crossing segments are neighbours before they cross |
| `LeanComputationalGeometry/Examples/GridWalk.lean` | a segment that attains the bound, and a diagonal that does not |
| `LeanComputationalGeometry/Examples/PointInPolygonHao.lean` | a square listed twice |
| `LeanComputationalGeometry/Examples/RingAssembly.lean` | two triangles that touch; an open path |
| `LeanComputationalGeometry/Examples/BufferNegative.lean` | growing does not undo shrinking |
| `LeanComputationalGeometry/Examples/Ears.lean` | worked examples: ears of the square and the L, and cutting them off |
| `LeanComputationalGeometry/Examples/EarRegion.lean` | worked examples: the region theorems for the square and the L, and the clockwise L |
| `LeanComputationalGeometry/Examples/TwoEars.lean` | worked examples: two ears of a pentagon, a square with collinear vertices, a comb, the square and the L |
| `LeanComputationalGeometry/Examples/EarClip.lean` | worked examples: ear clipping the square, the comb and the clockwise L; a flat ring with no ear |
| `LeanComputationalGeometry/Examples/Certificate.lean` | worked examples: index triangulations of the square and the comb checked, side-count balance, region coverage, vertex inclusion and area additivity, two wrong lists rejected |
| `LeanComputationalGeometry/Examples/Exact.lean` | worked examples: exact `Int` predicates, simplicity and ear clipping lifted to the real plane |
| `LeanComputationalGeometry/Axioms.lean` | the axiom audit |
| `scripts/joint_check.sh` | the joint check with the sibling libraries |
| `docs/LEAN_RS.md` | what lean-rs compiles from the exact integer layer, and why the real-valued layer stays out |
