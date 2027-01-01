# Coverage ledger

This is the single ledger of what LeanComputationalGeometry covers of classical planar
computational geometry. It is kept in step with the code: a row says only what is proved and
built today.

## How to read it

The target is the technical part of a standard computational geometry textbook: 52 topics, the
introductory overview and the implementation-library walkthrough excluded. The 52 rows below are
grouped by the mission's phases; complexity and the difficulty of exact geometric computation are
cross-cutting requirements tracked in the last section rather than as rows. The row titles name
topics, not the textbook's section numbers.

Status:

- **Complete**: the row's Definition of Done holds: a specification over the real plane, the main
  theorems, an executable algorithm where one is meant, its correctness, the degenerate cases
  stated, examples, and complexity where complexity is essential to the topic.
- **Partial**: some of that exists, and the Limitations column says what is missing.
- **Not Started**: nothing beyond what other rows provide.

Columns: Spec = mathematical semantics; Thm = main theorems; Alg = executable algorithm;
Corr = correctness proof of the algorithm; Cplx = complexity proof; Degen = degenerate cases
handled and stated; Ex = worked examples in `Examples/`. `✓` done, `~` partial, `–` none,
`n/a` not applicable.

## Definition of Done, per group

| Group | Definition of Done |
| --- | --- |
| Primitives (1–11) | real-valued definition on `Point2D`; a decision procedure stated as a proposition with an `iff` theorem; an `Int` (or exact `ℚ`) executable version with a theorem relating it to the real one through `IPoint.toPoint2D`; degenerate configurations (equal, collinear, cocircular points) covered by theorems |
| Polygons and convexity (12–22) | region/set semantics over `ℝ²`; algorithm on exact coordinates; soundness and completeness against the semantics (for hulls: output convex, contains every input, equals `convexHull ℝ` of the input, vertices from the input, termination); empty, singleton, duplicate and collinear inputs handled |
| Design techniques (23–30) | at least one concrete geometric problem per technique, with an executable algorithm, its correctness, and (where the technique is about efficiency) a cost bound in an explicit cost model |
| Randomized (31–36) | an explicit probability space (`PMF` / `MeasureTheory`), the randomness assumption, and for each algorithm which of correctness, success probability or expected cost is proved |
| Data structures (37–41) | construction, query (and update where meaningful), invariants, query results equal to the set-theoretic answer, cost bounds in a stated model |
| Techniques (42–47) | event order, sweep state and invariants formalised; output equals the specification (e.g. all intersecting pairs); degenerate cases and the scope of the theorems stated |
| Voronoi and Delaunay (48–51) | cells as sets; Delaunay via the empty-circle criterion proved equivalent to the `inCircle` determinant; duality; certificate verifiers for external output; cocircular, duplicate, collinear inputs stated |
| External memory (52) | the I/O model (`M`, `B`, block transfers) defined separately from the RAM model, with I/O bounds for representative algorithms |

## Ledger

### Primitives and geometric data types

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Points and vectors | Complete | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `Point2D`, `IPoint`, `IPoint.toPoint2D_injective`, `cross`, `dot`, `inner_eq_dot`, `dotI` | |
| 2 | Lines and rays | Partial | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `mem_line_iff_orient`, `mem_line_inter_iff` | rays not defined; lines are Mathlib `line[ℝ, a, b]` |
| 3 | Segments and segment intersection | Complete | ✓ | ✓ | ✓ | ✓ | n/a (O(1)) | ✓ | ✓ | `intersects_iff_intersectTest`, `intersects_iff_intersectTestI`, `crossingPoint_mem_relInterior` | |
| 4 | Circles | Partial | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `circumsphere`, `existsUnique_sphere`, `center_eq_of_mem`, `not_exists_equidistant_of_collinear`, `circumcenterQ_spec`, `circumcenterQ_eq_none_iff`, `inCircle_toPoint2D_Q` | circles are Mathlib `Sphere`s; the circumcenter is computed exactly in `ℚ` (`none` exactly for collinear points); circle–line and circle–circle intersections (irrational in general) are not formalised |
| 5 | Triangles | Complete | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `Triangle.mem_toSet_iff_containsTest`, `ITriangle.mem_toSet_iff` | |
| 6 | Orientation predicate | Complete | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `orient_eq_zero_iff_collinear`, `orient_toPoint2D` | |
| 7 | InCircle predicate | Complete | ✓ | ✓ | ✓ | ✓ | n/a (O(1)) | ✓ | ✓ | `inCircle_eq_mul`, `inCircle_pos_iff_sphere`, `inCircle_eq_zero_iff_sphere`, `inCircle_neg_iff_sphere`, `inCircleI_pos_iff` | collinear triples: no circle (`not_exists_equidistant_of_collinear`); the sign of `inCircle` there is not interpreted |
| 8 | Distance, squared distance, projection | Complete | ✓ | ✓ | ✓ | ✓ | n/a (O(1)) | ✓ | ✓ | `dist_sq_eq_sqDist`, `dist_projLine_le`, `isLeast_segSqDist`, `projLineQ_spec`, `closestOnSegQ_spec`, `segSqDistQ_isLeast` | exact rational projection and point–segment distance; the distance itself (a square root) is compared, never computed |
| 9 | Line intersection, circumcenter, circumcircle | Complete | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `lineInterQ_spec`, `lineClassQ_unique`, `lineClassQ_parallel`, `lineClassQ_same`, `circumcenterQ_spec`, `circumcenterQ_eq_none_iff`, `segInterQ_toSet`, `segInterQ_overlap_ne`, `inter_of_cross_ne_zero`, `disjoint_of_parallel`, `inter_collinear` | segment–segment intersection computed exactly in `ℚ` as empty, a point or a nondegenerate overlap segment, denoting exactly `segment ∩ segment` in every case (degenerate segments included) |
| 10 | Degeneracy and symbolic perturbation (SoS) | Partial | ✓ | ✓ | ✓ | ✓ | n/a (O(1)) | ✓ | ✓ | `orient_pert`, `orientSoS_ne_zero`, `orientSoS_of_ne_zero`, `orientSoS_spec`, `orientSoS_swap₁₂` | orientation only; perturbed InCircle and algorithms run on perturbed predicates not yet |
| 11 | Exact arithmetic and robustness | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `Exact.lean`, `ExactPolygon.lean`, `ExactRational.lean`, `toPoint2D_toQ` | `Int` and `ℚ` layers; bit complexity not modelled; `ℚ` not exported by lean-rs |

### Polygons and convex geometry

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 12 | Simple polygons, polygonal Jordan theorem | Partial | ✓ | ~ | ✓ | ✓ | – | ✓ | ✓ | `IsSimple`, `isSimpleI_iff`, `IsSimple.windingNumber_cases`, `IsSimple.closure_openRegion` | open region = interior of the closed one, and the two components, not proved |
| 13 | Polygon area and orientation | Complete | ✓ | ✓ | ✓ | ✓ | n/a (one pass) | ✓ | ✓ | `signedArea2_toRawPolygon`, `IsSimple.isCCW_or_isCW` | |
| 14 | Point in polygon (winding number) | Complete | ✓ | ✓ | ✓ | ✓ | n/a (one pass) | ✓ | ✓ | `windingNumber_toRawPolygon`, `region_toRawPolygon` | |
| 15 | Polygon triangulation | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `IsSimple.mem_region_iff_earClip`, `earClipI_sound`, `earClipI_complete`, `checkTriangulationI_sound` | every accepted certificate has `n - 2` triangles: open; no cost bound for `earClipI` |
| 16 | Convex polygons, convexity predicates | Partial | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `strictlyConvex_of`, `StrictlyConvex.isSimple`, `StrictlyConvex.isCCW`, `region_eq_convexHull`, `onBoundary_iff_mem_frontier`, `openRegion_eq_interior`, `halfPlanes_eq_convexHull`, `extremePoints_convexHull`, `turnsLeftI_iff`, `leftOfAllI_iff` | strictly convex polygons: simple, counterclockwise, region = hull, boundary = frontier, open region = interior; local convexity without distinct vertices does not suffice (`squareTwice_not_simple`); vertices = extreme points of the hull (`extremePoints_convexHull`, `vertex_notMem_convexHull_sdiff`); non-strict convex polygons (collinear consecutive vertices) are not formalised |
| 17 | Convex polygon containment, tangents, diameter | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `leftOfAllI_iff_mem_convexHull`, `farthestPairI_sound`, `diam_ptSet_eq`, `diameterViaHullI_sound` | containment by linear scan only (no `O(log n)` search); diameter by brute force over hull vertices (no rotating calipers); tangents not yet |
| 18 | Convex hull (monotone chain, Graham scan) | Complete | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | `monotoneChainI_correct`, `monotoneChainI_valid`, `monotoneChainCost_le`, `monotoneChainI_nodup`, `monotoneChainI_isSimple`, `monotoneChainI_isCCW`, `three_le_monotoneChainI_iff`, `region_monotoneChainI`, `onBoundary_monotoneChainI_iff`, `openRegion_monotoneChainI`, `extremePoints_monotoneChainI` | sound and complete for every input; non-collinear input gives a simple counterclockwise polygon whose region, boundary and open region are the hull, its frontier and its interior; `n ⌈log₂ n⌉ + 5 n` comparisons (unit-cost comparison model); output vertices are exactly the extreme points of the hull (`extremePoints_monotoneChainI`, `mem_monotoneChainI_iff_extreme`), for non-collinear input; Graham scan not formalised |
| 19 | Rotating calipers | Not Started | – | – | – | – | – | – | – | | |
| 20 | Polygonal domains, polygons with holes | Partial | ✓ | ✓ | ✓ | ✓ | n/a (one pass per ring) | ✓ | ✓ | `PolygonWithHoles.region`, `PolygonWithHoles.Valid`, `PolygonWithHoles.isClosed_region`, `PolygonWithHoles.isOpen_openRegion`, `PolygonalDomain.region`, `mem_region_iff_inRegionHolesI`, `mem_region_iff_inDomainI`, `rfc7946Oriented_spec`, `IPolygonWithHoles.ofGeoJSON` | OGC closed semantics (hole boundaries belong to the polygon); validity = simple rings, holes inside, hole interiors disjoint (interior connectedness not formalised); exact point-in-polygon-with-holes and point-in-MultiPolygon; RFC 7946 orientation check; triangulation of polygons with holes (earcut-style bridging) and area of a domain not formalised |
| 21 | Polygon intersection, union, difference, clipping | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `convexHull_inter_halfPlane`, `convexHull_clipQ`, `convexHull_clipManyQ`, `convexHull_clipManyQ_ring`, `RegionExpr.memI_iff` | half-plane clipping of any finite point set's hull and intersection of convex polygons, exact in `ℚ`, output a generating set (not a vertex ring; may contain interior and repeated points, size up to quadratic per clip); Boolean combinations of domains classified pointwise exactly; boundary construction for non-convex Boolean operations (Greiner–Hormann, Vatti, GEOS overlay) not formalised |
| 22 | Planar graphs, subdivisions, DCEL | Partial | ~ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `DCEL.Valid`, `DCEL.checkDCEL_iff`, `DCEL.even_card`, `DCEL.nextPerm`, `DCEL.origin_twin_prev`, `IDCEL.faceTurnsLeftI` | combinatorial DCEL with a decidable validity checker for external output; planar embedding (no crossings, faces as regions), Euler's formula and overlay construction not formalised |

### Algorithm design techniques

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 23 | Recursion | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `earClip` (well-founded recursion on `n`) | no cost model |
| 24 | Divide and conquer | Not Started | – | – | – | – | – | – | – | | |
| 25 | Incremental construction | Not Started | – | – | – | – | – | – | – | | |
| 26 | Greedy algorithms | Partial | ✓ | ✓ | ✓ | ✓ | ~ | ✓ | ✓ | `greedyStab_stabs`, `greedyStab_optimal` | one representative (1D interval stabbing, sound and optimal); the scan is linear but its cost is not stated as a theorem; no planar greedy example yet |
| 27 | Dynamic programming | Not Started | – | – | – | – | – | – | – | | |
| 28 | Linear programming | Not Started | – | – | – | – | – | – | – | | |
| 29 | Parametric search | Not Started | – | – | – | – | – | – | – | | |
| 30 | Reduction | Partial | ✓ | ✓ | n/a | ✓ | – | ✓ | ✓ | `orient_lift`, `liftRing_locallyConvex`, `liftRing_verticesLeft`, `liftRing_halfPlanes_eq_convexHull` | sorting → convex hull proved geometrically; the decision-tree lower bound is not formalised |

### Randomized algorithms

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 31 | Foundations of randomized algorithms | Not Started | – | – | – | – | – | – | – | | |
| 32 | Monte Carlo algorithms | Not Started | – | – | – | – | – | – | – | | |
| 33 | Las Vegas algorithms | Not Started | – | – | – | – | – | – | – | | |
| 34 | Randomized rounding | Not Started | – | – | – | – | – | – | – | | |
| 35 | Random sampling | Not Started | – | – | – | – | – | – | – | | |
| 36 | Randomized incremental construction | Not Started | – | – | – | – | – | – | – | | |

### Geometric data structures

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 37 | One-dimensional searching | Complete | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | `lowerBound_spec`, `lowerBoundCost_le`, `rangeCount_eq_card`, `rangeCountCost_le` | static sorted sequences only; no balanced search tree with updates |
| 38 | Segment tree | Not Started | – | – | – | – | – | – | – | | |
| 39 | Interval tree | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `IvTree.inv_build`, `IvTree.elems_build`, `IvTree.mem_query_iff`, `IvTree.mem_query_build` | correctness of build and stabbing query; balance and the `O(log n + k)` bound not formalised; no updates |
| 40 | Range tree, orthogonal range searching | Not Started | – | – | – | – | – | – | – | | |
| 41 | k-d tree, spatial indexing | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `KdTree.inv_build`, `KdTree.elems_build`, `KdTree.mem_rangeQuery_iff`, `KdTree.mem_rangeQuery_build` | correctness only; median splits and `O(√n + k)` not formalised; no nearest-neighbour search on the tree |

### Computational geometry techniques

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 42 | Plane sweep, Bentley–Ottmann | Partial | ✓ | ✓ | – | – | – | ~ | ✓ | `Sweep.adjacent_iff_of_gap`, `Sweep.exists_adjacent_before`, `Sweep.adjacent_before`, `Sweep.start_of_adjacent_disjoint` | the lemma that testing neighbours is enough, with several segments through one point; no algorithm with its queue and tree, no cost bound; vertical and overlapping segments excluded, and a common point at the left end of a segment is not covered |
| 43 | Geometric transformations | Partial | ✓ | ✓ | ✓ | ✓ | n/a | ✓ | ✓ | `orient_linMap`, `orient_rotation`, `sqDist_rotation`, `inCircle_rotation`, `inCircle_scale`, `affineQ_toPoint2D`, `orientQ_affineQ` | exact rational affine maps (`affineQ`) agree with the real maps and scale orientations by their determinant; the effect of general (non-similarity) affine maps on InCircle is not stated; rotations are real-valued only (irrational in general) |
| 44 | Geometric duality | Partial | ✓ | ✓ | n/a | n/a | n/a | ~ | ✓ | `dualLine`, `dualPoint`, `dual_aboveBy`, `dual_above_iff`, `dual_incident_iff` | vertical lines have no dual (slope form); duality of hulls and envelopes not yet |
| 45 | Fast and monotone matrix searching | Not Started | – | – | – | – | – | – | – | | |
| 46 | Topological sweep | Not Started | – | – | – | – | – | – | – | | |
| 47 | Topological walk | Not Started | – | – | – | – | – | – | – | | |

### Voronoi diagrams and Delaunay triangulations

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 48 | Voronoi diagrams, nearest neighbours | Partial | ✓ | ✓ | ~ | ✓ | – | ✓ | ✓ | `voronoiCell`, `mem_voronoiCell_iff_halfPlanes`, `convex_voronoiCell`, `nearestI_sound` | cells only; the diagram as a planar subdivision and an `O(n log n)` construction are not formalised; nearest neighbour is brute force |
| 49 | Closest pair | Partial | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | `closestPairI_sound`, `mem_allPairs_iff` | brute force `O(n²)`; divide-and-conquer `O(n log n)` not yet |
| 50 | Delaunay triangulation, empty circle, duality | Partial | ✓ | ✓ | ~ | ✓ | ~ | ✓ | ✓ | `EmptyCircle`, `emptyCircle_iff_inCircle_nonpos`, `circumcenter_mem_voronoiCell`, `emptyCircle_of_mem_voronoiCell`, `emptyCircle_iff_voronoi`, `checkDelaunayI_sound`, `checkDelaunayI_voronoi`, `delaunayBruteI`, `mem_delaunayBruteI_iff` | duality at the level of triangles and Voronoi vertices (both directions); brute-force `O(n⁴)` enumeration sound and complete for the empty-circle property; cocircular, repeated and collinear sites shown (`Examples/Delaunay.lean`: overlapping output, non-unique triangulations); the certificate does not check tiling of the hull, and that the brute-force output tiles the hull in general position is not proved; no `O(n log n)` construction (flips, incremental) |
| 51 | Farthest-point Voronoi diagrams | Partial | ✓ | ✓ | ~ | ✓ | – | ✓ | ✓ | `farCell`, `mem_farCell_iff_halfPlanes`, `convex_farCell`, `farCell_tie_of_mem_convexHull`, `farthestI_sound` | cells and brute-force farthest site only; the diagram as a subdivision and its construction are not formalised |

### External memory

| # | Topic | Status | Spec | Thm | Alg | Corr | Cplx | Degen | Ex | Main names | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 52 | I/O model, external-memory algorithms, sweep and data structures | Not Started | – | – | – | – | – | – | – | | |

## Cross-cutting requirements

| Requirement | State |
| --- | --- |
| Asymptotic notation, recurrences | not started; Mathlib's `Asymptotics.IsBigO` to be reused |
| Cost models (RAM operation counts vs. bit complexity vs. I/O) | comparison-count model: binary search `⌊log₂ n⌋ + 1` (`lowerBoundCost_le`), merge sort `n ⌈log₂ n⌉` (`msortCost_le`), monotone chain `n ⌈log₂ n⌉ + 5 n` (`monotoneChainCost_le`); bit complexity and I/O not modelled |
| Exactness | executable code is on `Int` (`Exact*.lean`, sorting, hulls, trees) and on `ℚ` (`ExactRational.lean`: intersections, projections, closest points, circumcenters, affine maps), each proved equal to the real definitions; no floating point anywhere; the `ℚ` layer is not exported by lean-rs (see `docs/LEAN_RS.md`) |
| Trust boundary | no `sorry`, no `axiom`; `Axioms.lean` pins every main theorem to `propext`, `Classical.choice`, `Quot.sound` |

## Open problems and resume point

- **`n - 2` for every accepted certificate** (row 15). *Investigation (Mission 2).* Target:
  `theorem IsTriangulation.length_eq (hP : P.IsSimple) (h : P.IsTriangulation ts) :
  ts.length = P.n - 2`. No counterexample exists, by the following analysis, so the
  specification is believed sufficient; the theorem is not proved yet.
  * The side balance forbids skipping a collinear vertex and forbids T-junctions: a side
    `u → w` with a vertex `v` inside it would need `w → u` in another triangle, whose interior
    overlaps those on the `u v`, `v w` sides (`pairwise_disjoint`), or a polygon edge `u → w`.
  * Disjoint interiors (`pairwise_disjoint`) and covering (`mem_region_iff`) are proved, every
    vertex is used (`exists_triangle_at_vertex`), each polygon edge is a side exactly once
    (`sideCount_eq_reverse_add_one`), so `3 T = 2 E_int + n` (`sideCount_sum_eq_three_mul_length`).
  * The missing step is Euler's relation `T = E_int + 1` for the triangulated disk.
  * Planned proof, avoiding general Euler: strong induction on `n` by splitting along an internal
    side. An internal side `u v` is an `IsDiagonal` (its open segment lies in the open region:
    the two triangles on it cover a neighbourhood of it), the triangles split by side of the
    diagonal into certificates of the two chains (`chain`, `IsDiagonal.disjoint_openRegion_chain`),
    and `T = (k + 1 - 2) + (n - k + 1 - 2) = n - 2`. Blocking lemmas: (i) every internal side is a
    diagonal; (ii) restriction of a certificate to a chain keeps the side balance.
- **Delaunay tiling** (row 50). `checkDelaunayI` is a local empty-circle check only; this is now
  stated by theorems (`checkDelaunayI_nil`, `checkDelaunayI_sublist`). A full certificate (tiling
  the convex hull, disjoint interiors, all sites used) needs the triangulation certificate
  generalised to interior vertices: triangles indexing a vertex array `V`, the boundary a ring
  `ι : Fin P.n → Fin m` into it, side balance against the boundary edges. The winding-number
  cancellation (`IsTriangulation.sum_sides_eq`) carries over unchanged; what is missing is that
  the hull ring from `monotoneChainI` is a simple counterclockwise polygon (simplicity of a
  strictly convex polygon) so that its region is `convexHull ℝ S`. Construction algorithms
  (Lawson flips) are planned on top of that certificate.
- **Topological half of the polygonal Jordan theorem** (row 12).
- ~~Monotone chain completeness~~ (row 18): resolved, `monotoneChainI_valid` (Mission 2).
- **Delaunay tiling** (row 50): `checkDelaunayI` checks empty circles only; checking that the
  triangles tile the convex hull of the sites (a triangulation of a point set rather than of a
  polygon ring) is open.
- **Resume order** (state after the GIS / 3-D / sphere mission):
  1. Row 15: every internal side of an accepted polygon triangulation is an `IsDiagonal`, then the
     diagonal-splitting induction for `n - 2`.
  2. Row 16: non-strict convex polygons (collinear consecutive vertices): reduce to the strictly
     convex ring obtained by dropping straight vertices.
  3. Row 50: point-set triangulation certificate (boundary ring into a vertex array), then the
     tiling half of the Delaunay certificate and Lawson flips.
  4. Row 21: reduce the clipping output to its extreme points (a `ℚ` monotone chain), and
     non-convex overlay through the DCEL (row 22).
  5. Row 20: triangulation of polygons with holes by bridging holes to the outer ring.
  6. Rows 17, 19: rotating calipers, `O(log h)` point location, tangents.
  7. Remaining Not Started rows (randomized, external memory) and the sweep algorithm.

Status counts at this resume point: 11 Complete, 22 Partial, 19 Not Started.

## Beyond the textbook: extremal problems

Not one of the 52 rows. `Extremal.lean` bridges `orient` and `orientI` to the Heilbronn area of
Leaps in Bounds' statements. `Extremal/Area.lean` proves the Lebesgue measure of a triangle is
`|orient| / 2` and that interior-disjoint triangles in a region have total area at most its
measure; `Extremal/Fan.lean` gives `n − 2` interior-disjoint triangles on `n` points with no three
collinear; `Extremal/Maximin.lean` the general facts of maximin problems on finite configurations;
`Extremal/OrderType.lean` the Grassmann–Plücker relations, order types and the four-point
convex-position criterion; `Extremal/Heilbronn.lean`, `Extremal/Crossing.lean` and
`Extremal/NoThreeInLine.lean` apply them. Audit and roadmap: [`EXTREMAL_ROADMAP.md`](EXTREMAL_ROADMAP.md);
research ledger with the constants: [`LEAPS_IN_BOUNDS.md`](LEAPS_IN_BOUNDS.md); searches:
`research/extremal/`.

Effect on the rows: row 15 (triangulation) gains a measure-theoretic statement for fans (area
additivity), not a full triangulation of the hull; row 10 (degeneracy) gains order types, which
the symbolic perturbation does not yet use. Status counts are unchanged.

Later additions, also outside the 52 rows:

- `Overlay.lean`: the boundary of a Boolean combination lies on the input's edges, and which pieces of it
  stay (extends row 21).
- `OverlayShared.lean`: the same where two edges lie on each other, with and without holes. Not covered: the
  end points of the edges, and dropping lines and points without area in general.
- `Sectors.lean`, `RingAssembly.lean`, `OverlayRings.lean`: as many boundary segments depart from a point as
  arrive, so they can be joined into rings.
- `Arrangement.lean`, `ArrangementWinding.lean`: cutting the edges of the input gives such segments, without
  general position, and the rings describe the result of a bounded overlay. Not covered: that the rings can be
  chosen simple, which of them are holes, rounding of the crossings, and any program that computes them.
- `GridWalk.lean`: a segment from one grid cell to another meets at most as many cells as there are index steps
  between them, plus one. Not covered: programs that walk through the cells, rounding.
- `Sweep.lean`: for finitely many segments, none vertical and any two with at most one common point, two that meet
  are neighbours on the sweep line from the last event before. Not covered: overlapping and vertical segments, the
  queue and the tree of the algorithm, and a program.
- `SimplifySimple.lean`: a tolerance below half the least distance between edges that are not neighbours keeps
  a Douglas–Peucker ring simple. Not covered: crossings between different rings, and thinning by distance
  between successive points.
- `BooleanAreas.lean`: relations between the areas of the four Boolean operations, and the effect of swapped
  coordinates on the direction of a ring.
- `PointInPolygonHao.lean`: point in polygon by counting crossings to the left, for valid polygons with
  holes. Not covered: floating-point coordinates and rings that are not closed.
- `CircleRing.lean`: the area of a circle drawn with `n` points, in the plane. Not covered: on the sphere.
- `BufferNegative.lean`: buffers with a negative distance. Not covered: their arcs and rings.
- `Buffer.lean`: the buffer of a region as a set, and that of a polygon as the polygon together with the
  buffers of its edges. Not covered: the rings of the boundary.
- `BufferArc.lean`: the error when arcs are replaced by chords, for the regular polygon and for each piece
  of an arc at a corner. The whole buffer of a polygon with different pieces at each corner is not covered.
- `Polygon/Centroid.lean`: the centre of mass of a polygon as the integral of the position, counted with
  the winding number (extends row 13); `Polygon/CentroidHoles.lean`: with holes.
- `Extremal/Configuration.lean`: scores of any arity `k` (`IsSpread`), existence of optima,
  relabelling, restriction, maps; separation in a metric space (`IsSep`): pigeonhole against
  coverings, the optimum tends to zero in a compact set, maximal packings cover, packing
  numbers bound covering numbers, isometries and scaling. The triple theory of `Maximin.lean`
  is the case `k = 3` (`isSpread3_iff`).
- `Interval/Arith.lean`, `Interval/BranchBound.lean`: exact rational interval arithmetic with
  enclosure and isotonicity theorems, expressions and their interval evaluation, and a verified
  branch and bound (`provePos_sound`, `lowerBound_le`, `min_bracket`); completeness is not
  claimed. Examples in `Examples/Interval.lean`.
- `VoronoiCover.lean`: exact covering radius of a convex polygon by finitely many sites, with
  matching upper and lower bounds (`coverRadius_eq`), computed by clipping the polygon with the
  bisectors (row 21's `clipManyQ`) and taking the farthest generator of each cell piece. This
  extends row 48 (Voronoi cells) by an application; the row's status is unchanged.
