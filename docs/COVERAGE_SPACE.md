# Coverage ledger: ℝ³, S² and ℝⁿ

This ledger tracks the spatial, spherical and arbitrary-dimensional geometry. The planar ledger is
`docs/COVERAGE.md`; the two are kept apart. Status words and columns are those of the planar
ledger: **Complete** (specification, theorems, executable algorithm where meant, correctness,
degenerate cases, examples), **Partial** (the Limitations column says what is missing),
**Not Started**.

All points are Mathlib's `EuclideanSpace ℝ (Fin n)`: `Point2D`, `Point3D` and `PointN n` are
reducible abbreviations, equal by `rfl` to LeanGeodesy's `E2` and `E3` (checked in
`scripts/joint_check.sh`). The sphere is Mathlib's `Metric.sphere (0 : Point3D) 1`.

## Common foundation

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| F1 | Points of ℝⁿ, ℝ², ℝ³ as one type family | Complete | `PointN`, `Point2D`, `Point3D` | |
| F2 | n-dimensional orientation, 2-D and 3-D as specialisations | Complete | `orientN`, `orient_eq_orientN`, `orient3d_eq_orientN`, `orientN_ne_zero_iff_affineIndependent`, `orientN_eq_zero_iff_not_affineIndependent` | `orientN n p ≠ 0 ↔ AffineIndependent ℝ p` for every `n`; the earlier `n = 2, 3` proofs remain |
| F3 | Membership in the convex hull of finitely many points, any dimension | Complete | `Hull.InHull`, `Hull.inHull_iff`, `Hull.InHull.mem`, `Hull.InHull.of_mem`, `Hull.gram_det_ne_zero`, `Hull.coords_eq`, `Hull.inHull_map_iff`, `Hull.inHull_rat_iff` (`HullDecision.lean`) | sound and complete without general-position assumptions (Carathéodory); exact over `ℚ` and equal to the real condition; exponential in the dimension |

## Three-dimensional geometry

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| R1 | Cross product, scalar triple product | Complete | `cross3` (Mathlib `⨯₃`), `orient3d_eq_inner_cross3`, `orient3d_origin_eq_triple` | |
| R2 | orient3d | Complete | `orient3d_def`, `orient3d_eq_det`, `orient3d_swap₁₂`…, `orient3d_toPoint3D` | sign convention: `orient3d 0 e₁ e₂ e₃ = 1` (opposite to Shewchuk's) |
| R3 | Coplanarity | Complete | `orient3d_eq_zero_iff_coplanar`, `orient3d_ne_zero_iff_affineIndependent`, `coplanar_iff_coplanarI` | |
| R4 | Planes, half-spaces | Complete | `plane_eq_affineSpan`, `plane_eq_univ_of_collinear`, `convex_halfSpace`, `isClosed_halfSpace` | metric facts (unit normal, distance to a plane) not formalised |
| R5 | Triangles, tetrahedra, barycentric coordinates | Complete | `bary_sum`, `bary_smul_sum`, `mem_convexHull_iff_tetraContainsTest`, `mem_convexHull_iff_tetraContainsTestI`, `mem_convexHull_triple_iff` | degenerate (coplanar) tetrahedra: the test accepts the whole plane (example recorded) |
| R6 | Signed volume | Complete | `signedVolume`, `orient3d_eq_six_mul_signedVolume`, `volume_tetrahedron`, `volume_tetrahedron_signedVolume` (`Space3D/Volume.lean`) | the Lebesgue measure of `conv {a,b,c,d}` is `|orient3d a b c d| / 6`; proved via the six ordered simplices of the unit cube |
| R7 | InSphere predicate | Complete | `insphere_eq_det`, `insphere_eq_of_dist_eq`, `insphere_pos_iff`, `insphere_eq_zero_iff_cospherical`, `insphere_toPoint3D` | nothing is claimed for coplanar `a, b, c, d` |
| R8 | Triangle–triangle intersection | Complete | `triTriQ`, `triTriQ_iff`, `hulls_meet_iff`, `diffs` (`Space3D/Intersection.lean`); filter: `not_intersect_of_pos`, `not_intersect_of_separatedI` | sound and complete exact test on rational points, by reduction to `0 ∈ conv(A − B)` and the hull decision F3; covers coplanar, vertex and edge contact, overlap, containment and degenerate triangles (examples in `Examples/Intersection.lean`); exponential-size enumeration, not the Devillers–Guigue algorithm; the separation filter remains a fast sufficient test |
| R9 | Ray–triangle intersection | Complete | `rayTriQ`, `rayTriQ_iff`, `rayHits_iff_segment`, `rayReach`, `rayHits_zero_iff`, `hitSet_convex`, `hitSet_isClosed`, `hitSet_subset_Icc`, `exists_first_hit`; Möller–Trumbore: `mt_solves`, `mt_unique`, `rayHitsTriangle_iff`, `not_rayHits_of_mtDet_eq_zero` | sound and complete exact test for every configuration (parallel, coplanar, degenerate triangle, origin inside or on the boundary); the zero direction is a valid ray equal to `{o}`; hit parameters form a closed convex set, bounded for nonzero direction, with a first hit exactly when there is a hit; unique hit for non-parallel rays; the executable result is a Boolean, not yet the interval or the first parameter as a rational number |
| R10 | AABB (any dimension) | Complete | `IBox.intersects_iff_overlapTest`, `bbox_least`, `IBox.toSet_inter_nonempty_iff` | |
| R11 | 3-D convex hull | Partial | `Hull.InHull`, `Hull.inHull_iff`, `Hull.inHull_rat_iff` | exact decision of membership in the convex hull of finitely many rational points in any dimension (so a candidate vertex set `V ⊆ S` has the same hull as `S` iff every point of `S` passes); supporting planes, facets and H-representation certificates not formalised |
| R12 | Tetrahedral decomposition | Partial | `kuhn_orient3dI`, `kuhn_sum_orient3dI`, `cube_eq_iUnion_kuhn`, `volume_kuhn`, `volume_unitCube`, `kuhn_aedisjoint`, `measure_inter_eq_zero_of_sum_eq` (`Space3D/KuhnVolume.lean`) | Kuhn split complete as a decomposition up to null sets (covering + volume sum ⇒ null pairwise intersections, a general certificate principle); a general executable tetrahedralisation checker not formalised |

## Rigid motions and camera geometry

Normalized cameras (no intrinsics matrix yet), vectors `Fin 3 → ℝ`, module
`Space3D/Camera.lean`. Hartley & Zisserman, *Multiple View Geometry*, is the
reference for the topics below; only what is listed in "Main names" is proved.

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| C1 | Rigid motions `R x + t`: composition, inverse, distance, orientation (`det R`) | Partial | `rigid_comp`, `rigid_inv_left`, `dot_orthogonal`, `dist_rigid`, `orient3d_linear` | not yet on `Point3D`/`orient3d` directly; SE(3) as a group not packaged; volume change (`|det|`) is Mathlib's `addHaar_image_linearMap`, used in R6 |
| C2 | Affine ≠ rigid | Counterexample | `scale_not_isometry`, `shear_det_one_not_isometry` | |
| C3 | Euler angles, gimbal lock | Partial | `rotZ_mul`, `euler_gimbal_lock` | only the z–y–z degeneracy at middle angle 0 |
| C4 | Quaternions, double cover | Partial | `quaternion_double_cover`, `quaternion_conj_normSq`, `quaternion_conj_re`; `quatRot`, `quatRot_mulVec`, `quatRot_mul`, `quatRot_one`, `quatRot_star`, `quatRot_neg`, `quatRot_transpose_mul`, `det_quatRot`, `quatRot_mem_SO3`, `unitQ`, `unitRot`, `quatRot_eq_one_iff`, `quatRot_eq_iff` (`Space3D/Rotation.lean`) | unit quaternions → SO(3) is a monoid homomorphism given by conjugation, with kernel `{±1}` and fibres exactly `{q, −q}`; `quaternion_double_cover` alone only stated sign invariance; surjectivity onto SO(3) not proved |
| C5 | Pinhole projection, cheirality | Partial | `image`, `project?`, `project?_eq_some_iff`, `image_of_depth_zero`, `image_neg`, `camCoords`, `unproject_project`, `Intrinsics`, `pixel`, `image_of_pixel`, `InFrustum`, `inFrustum_iff`, `InFrustum.smul`, `InFrustum.add` (`Space3D/Pinhole.lean`) | the valid projection is defined only for positive depth; the formula's value at depth zero and its blindness to the sign of depth are counterexamples; distortion and multi-camera intrinsics (fundamental matrix) not formalised |
| C6 | Epipolar constraint (essential matrix `[t]ₓ R`) | Complete (normalized cameras) | `epipolar` | fundamental matrix with intrinsics not formalised |
| C7 | Homography of a plane | Complete (normalized cameras) | `homography` | |
| C8 | Triangulation: uniqueness for non-parallel rays | Partial | `eq_zero_of_smul_eq`, `triangulation_unique` | existence and reprojection error not formalised |
| C9 | Degeneracies: pure rotation, scale, similarity gauge | Complete | `pure_rotation_depth`, `image_scale`, `image_similarity` | |

## Meshes and polyhedra

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| M1 | Combinatorial triangle meshes: closed, oriented, vertex-manifold, Euler characteristic as separate executable tests | Partial | `Meshes.Closed`, `Meshes.Oriented`, `Meshes.vertexManifold`, `Meshes.eulerChar`, `Meshes.tetra_valid`, `Meshes.octa_valid` | tests checked on examples by `decide`; no general theorem (e.g. closed + oriented + manifold + connected ⇒ χ even) |
| M2 | Closed ⇏ oriented; closed + oriented ⇏ manifold | Counterexample | `Meshes.tetra_flipped`, `Meshes.bowtie_not_manifold` | |
| M3 | Geometric validity: no self-intersection, inside/outside, volume of a polyhedron | Not Started | | R6 now gives tetrahedron volume; polyhedron volume by signed-tetrahedron sums needs a decomposition theorem and R8 completeness |
| M4 | Simplicial complexes, polytopes, CSG, Minkowski sums, (signed) distance functions, Hausdorff distance | Not Started | | |

## Spherical geometry

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| S1 | Points of the sphere | Complete | `S2`, `mem_S2_iff` | |
| S2 | Great circles, spherical orientation | Complete | `orientS`, `orientS_def`, `orient3d_origin_eq_inner`, `orientS_antipodal` | antipodal points: `orientS a (-a) c = 0` for every `c` |
| S3 | Great-circle arcs | Partial | `arc`, `arc_antipodal`, `gnomonic_image_arc` | the arc between antipodes is the two points only (`arc_antipodal`); arcs are handled inside an open hemisphere |
| S4 | Intersection of spherical sets, arc intersection | Partial | `intersectsS2_iff`, `gnomonic_image_inter`, `intersectsS2_arc_iff`, `intersectsS2_arc_iff_intersectTest`, `not_intersectsS2_iff_of_antipodal`, `not_intersectsS2_iff_of_equator` | `Intersects_{S²}(A, B) ↔ Intersects_{ℝ²}(g A, g B)` for any sets in the open upper hemisphere, arcs decided by the segment test; the hypothesis is necessary (antipodal and equator counterexamples); sets not inside one open hemisphere not covered |
| S5 | Spherical triangles, polygons, point in polygon | Partial | `sphTriangle`, `orientS_smul_sum`, `sphTriangle_subset_upperHemi`, `mem_sphTriangle_iff_containsTest`, `mem_sphTriangle_iff_mem_toSet`, `isCCW_gnomonicTri_iff`, `gnomonic_image_sphTriangle`, `sphTriangle_eq_sphHull`, `not_sphTriangle_subset_upperHemi_of_cw` | spherical triangles with vertices in the open upper hemisphere: point in triangle = planar edge test on the gnomonic images, the triangle is the spherical hull of its vertices and stays in the hemisphere when counterclockwise (clockwise order: counterexample reaching the south pole); spherical polygons with more vertices and triangles not inside one open hemisphere not covered |
| S6 | Spherical convexity, spherical convex hull | Partial | `sphHull`, `gnomonic_image_sphHull`, `gnomonic_image_segment` | hulls of sets in the open upper half-space equal planar hulls after the gnomonic projection; sets not inside an open hemisphere not covered |
| S7 | Spherical triangulation | Not Started | | |
| S8 | Spherical Voronoi diagram | Partial | `sphVoronoiCell`, `sphVoronoiCell_eq` | cells = chordal Voronoi cells of ℝ³ cut by the sphere; the diagram as a subdivision not formalised |
| S9 | Spherical Delaunay triangulation | Not Started | | needs the 3-D convex hull |

## Maps between ℝ², ℝ³ and S²

Rows renumbered P1–P6 (formerly M1–M6) so that the IDs do not clash with the mesh rows M1–M4 above; contents unchanged.

| # | Map | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| P1 | ℝ² → ℝ³ plane embedding, ℝ³ → ℝ² orthogonal projection | Complete | `embed`, `proj`, `proj_embed`, `orient3d_embed`, `orient3d_embed_eq_zero` | |
| P2 | S² → ℝ³ inclusion | Complete | `S2` is a subset of `Point3D` | |
| P3 | ℝ³ \ {0} → S² radial projection | Complete | `radial`, `radial_mem`, `orientS_radial` | |
| P4 | Gnomonic projection of the open hemisphere | Complete | `gnomonic`, `gnomonicInv`, `gnomonic_injOn`, `gnomonic_image_upperHemi`, `orient_gnomonic`, `orient_gnomonic_pos_iff`, `gnomonic_image_arc` | upper hemisphere `z > 0`; other hemispheres by a rotation (not stated) |
| P5 | Stereographic projection of S² minus a point | Complete | `stereoS2` (Mathlib `stereographic'`), `stereoS2_source`, `stereoS2_target` | |
| P6 | No global flattening | Complete | `not_exists_continuous_surjective` | |

## Spatial indexes in any dimension

The 2-D tile quadtree, Morton and Hilbert orders are in LeanGeodesy (`Tiles/`); here they are
generalised to `d` dimensions, and the `d = 2` Morton code is identified with LeanGeodesy's by a
theorem in the joint check (`morton_eq_mortonD`).

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| I1 | Morton order in `d` dimensions | Complete | `mortonD`, `mortonEquivD`, `decodeD_mortonD`, `mortonD_decodeD`, `mortonD_div_pow`, `mem_cell_iff_mortonD_mem_Ico`, `mem_mortonCellQueryD`, `mortonD_two_succ` | locality: counterexamples only (`mortonD_adjacent_far`, `mortonD_consecutive_far`, `not_mortonD_consecutive_adjacent`); no distance preservation is claimed |
| I2 | Hilbert order | Partial | (LeanGeodesy, 2-D) | 3-D and `d`-dimensional Hilbert orders not formalised |
| I3 | Quadtree / octree cells (`2^d`-trees) | Complete | `OCell`, `OCell.mem_children_iff`, `OCell.mem_iff_exists_child`, `OCell.children_disjoint`, `OCell.contains_iff_code_prefix` | cell adjacency in `d` dimensions not stated |
| I4 | Point-region `2^d`-tree with box query | Partial | `PRTree.mem_rangeQuery_build` | sound and complete; no cost bound |
| I5 | k-d tree in `d` dimensions | Partial | `KdTreeD.mem_rangeQuery_build`, `KdTreeD.axesCycle_build` | sound and complete; balance and query cost not formalised |
| I6 | Hierarchical spatial partition: cost | Partial | `mortonD_lt` (code length `d k` bits), aligned cell = one code interval of length `2^(d j)` | visited-node counts not formalised |

## Across the three libraries (the joint library)

Theorems that need two or three of LeanGeodesy, LeanGeospatial and this library live in
LeanGeodesy's `joint/` directory and are built only by `scripts/joint_check.sh`.

| Topic | Main names | Notes |
| --- | --- | --- |
| One plane, one space, one unit sphere | `rfl` examples in `Joint/Basic.lean`, `unitSphereHomeomorph`, `chordDist_eq_dist` | the unit sphere is the same set in the three libraries; as a type, Mathlib's subtype and LeanGeodesy's `UnitSphere` differ and are related by a distance-preserving homeomorphism (LeanGeodesy's) |
| Radial projection | `radial_eq_radialProj` | this library's `radial` is LeanGeospatial's `radialProj` read in `ℝ³` (both were added independently; they agree by `rfl`) |
| Stereographic projections | `stereographic_eq_two_smul_stereoProj` | LeanGeodesy's (from the south pole onto the tangent plane at the north pole) is twice LeanGeospatial's (from the north pole onto the equatorial plane) after reflection in the equator; Mathlib's `stereographic'` is not identified with either |
| Gnomonic projection in geodetic coordinates | `gnomonic_spherePoint`, `radial_spherePoint` | `(cot φ cos λ, cot φ sin λ)`, independent of the radius |
| Spherical Voronoi cells | `sphVoronoiCell_eq_geoDist`, `sphVoronoiCell_eq_chordDist` | the cells for LeanGeodesy's geodesic and chord distances |
| Sphere ↔ ellipsoid topology | `rcc8_sphere_ellipsoid_iff`, `de9im_sphere_ellipsoid_eq`, `rcc8_unitSphere_ellipsoid_iff` | LeanGeodesy's linear homeomorphism with LeanGeospatial's invariance theorems |
| Worked pipeline | `arcs_AB_intersect`, `arcs_CD_disjoint`, `arc_intersects_iff_intersectTestI` | arcs given by latitude and longitude, projected gnomonically, decided by `intersectTestI`, concluded as LeanGeospatial `Intersects` on the sphere |
