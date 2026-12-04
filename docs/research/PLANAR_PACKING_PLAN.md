# Planar packing foundations: research plan

## Scope and baseline

This work develops reusable finite-configuration, packing, covering, and extremal-geometry foundations in this repository. The immediate application is packing unit disks in a disk; the intended abstractions should also apply to squares, equilateral triangles, disk covering, and compact planar regions. No independent repository or sibling-library dependency is introduced.

Baseline checkout: `codex` at `7f12ee304846bd382f01f3f4f4e460d16d741a35` (`origin/main` at audit time). Lean is `v4.35.0`; Mathlib is pinned by `lake-manifest.json` to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The working tree was clean at the start of the audit.

## Existing foundations (P0.1)

The plane is already Mathlib's `EuclideanSpace ℝ (Fin 2)`: `ComputationalGeometry.Point2D` is a reducible abbreviation, as required by `AGENTS.md`. No new point type is appropriate.

`Extremal/Configuration.lean` already supplies the general finite-point score predicate and separation theory. In particular:

* `IsSpread k f K a x` says all indexed points lie in `K`, and every embedding of a `k`-point subconfiguration has score at least `a`.
* `exists_optimal` applies when `k ≤ n`, `f` is continuous, `K` is compact and nonempty. It attains the maximum of the minimum score.
* `IsSep K δ x` is exactly membership in `K` plus pairwise distance at least `δ`. `isSep_iff_isSpread` identifies it with the score `dist` at arity two.
* `exists_optimal_sep` requires `2 ≤ n`, compact `K`, and nonempty `K`. It attains a maximum separation, which can be zero for degenerate regions; positivity is not implicit.
* `IsSep.injective` separately requires `0 < δ`. `IsSep.le_of_cover` uses a cover by fewer than `n` closed balls and yields `δ ≤ 2r`. `IsSep.eventually_le` requires compact `K` and `ε > 0`.
* `IsSep.snoc` adds a point whose distance from every existing point is at least `δ`; `IsSep.cover_of_maximal` and `exists_cover_of_not_isSep` give the corresponding finite-cover statement.
* `IsSep.isometry` maps points from `K` into a target set under an isometry. `IsSep.smul` scales separation by `|c|`; it does not assume `c > 0`.
* `IsSpread` already provides relabelling, restriction to embeddings, deletion, region monotonicity, and score-preserving maps. These are the right sources for packing reindexing and monotonicity lemmas.

Other audited modules provide adjacent tools, not a disk-packing API: `Distance.lean` identifies `sqDist` with the square of Mathlib distance; `Circle.lean` treats circumcentres and the Delaunay InCircle determinant; `ExactCircle.lean` gives exact integer-coordinate circle predicates. `Voronoi.lean`, `FarthestVoronoi.lean`, `Delaunay.lean`, and `VoronoiCover.lean` formalize nearest/farthest cells, empty circles, and exact covering radii of rational convex polygons. `Extremal/Area.lean` already proves triangle-area and finite additivity bounds. None of these defines equal-radius disks packed inside an arbitrary region, erosion, circle-in-circle optimality, or a circle-packing witness checker.

### Design consequences

1. Reuse `IsSep`; do not create another pairwise-distance predicate.
2. Keep geometric feasibility (closed-ball inclusion and open-ball disjointness) explicit and connect it to `IsSep` only under hypotheses that justify the connection.
3. For arbitrary metric spaces, do not infer a center-distance bound from disjoint open balls. Such an implication needs a suitable geodesic/midpoint or normed-space hypothesis.
4. Treat `n = 0`, `n = 1`, zero radius, empty regions, and degenerate compact regions explicitly. The compact maximin theorem is not itself a positive-radius theorem.
5. Keep the rational checker executable and its soundness theorem separate from optimality proofs. An upper-bound witness cannot establish a lower bound.
6. Keep the dependency direction general theory → planar specialization → external statement adapter. Avoid making the general packing API depend on Leaps in Bounds.

## External specification snapshot (P0.2)

The canonical external repository is `daniel-munro/leaps-in-bounds`. Its `main` was fixed at commit [`a6ae5665c5c18bafae09da57a4693987a29082e7`](https://github.com/daniel-munro/leaps-in-bounds/commit/a6ae5665c5c18bafae09da57a4693987a29082e7) during this audit. The fixed source set and registered circle-in-circle rows are recorded in [CIRCLE_IN_CIRCLE_TARGETS.md](CIRCLE_IN_CIRCLE_TARGETS.md).

The external trusted statement defines `Plane := EuclideanSpace ℝ (Fin 2)`. `IsPacking R c` requires `0 ≤ R`, inclusion of every closed unit disk in the closed radius-`R` disk centered at zero, and disjointness of the open unit disks for distinct indices. `LowerBound n a` quantifies over every `R` and every packing; `UpperBound n a` supplies a packing. The existing Python witness checker accepts `format: points` and checks upper bounds exactly; it is not a lower-bound prover. Do not modify that external trusted statement.

## Dependency-ordered implementation plan

| Milestone | Work | Main dependencies | Completion evidence |
|---|---|---|---|
| P0 | Audit existing definitions and external source snapshot; keep this plan and the target ledger current | Existing modules and fixed external SHA | Audited signatures and provenance are recorded; README links to both documents |
| P1 | Define equal-radius ball packing and erosion; prove erosion laws, the normed-space open-ball/separation equivalence, and packing invariances | Metric balls, `IsSep`, isometries, scalar actions | Theorems state their metric/geodesic/normed hypotheses and explicitly cover degenerate radii |
| P2 | Maximal separation and maximal feasible radius on compact regions | `exists_optimal`, closedness of feasibility, compact products | Existence of an attained optimum, with all nonemptiness and boundedness hypotheses visible |
| P3 | Disk containment, circle-in-circle specialization, and equivalence with separation in the unit disk | P1, P2, closed-ball geometry | Both directions and `D_N > 0` prove `R(N) = 1 + 2 / D_N` for `N ≥ 2` |
| P4 | Area and second-moment lower bounds | Mathlib Lebesgue measure and inner-product identities | General bounds, equality conditions, and exact `N = 2,3` consequences |
| P5 | Circular order of directions and radial distance inequalities | `Real.Angle`/`Complex.arg` or Mathlib angle APIs | Cyclic-gap theorem, unequal-radius distance bound, and resulting all-`N` circle bound |
| P6 | Construct regular polygons and prove exact global optimality for `N = 1..7` | P2–P5 | Feasibility and lower bound are both proved for every real container radius |
| P7 | Rational-coordinate checker, soundness, negative cases, and external witness conversion | Exact rational/integer geometry; P1 and P3 | Soundness theorem, acceptance/rejection examples, and no float-based proof assumptions |
| P8 | Plain external lower/upper adapters for `N = 1..7`, RadicalBound adapters and certificate ingestion for `N = 4,6,7` | Exact internal theorems; fixed external definitions | Fixed-SHA compatibility checks and successful official ingestion; no trusted statements changed |
| Final | Update README and research ledgers; run module builds, full build, axiom audit, negative/positive checks, and four-library joint check | All milestones; unchanged sibling APIs | All required checks pass; report exact SHA, assumptions, theorem types, and remaining blockers |

P9 (a literature and methods ledger for `N = 8..36`, plus comparison of general bounds and future proof methods) begins only after P0–P8. Large numerical searches are explicitly out of scope for this mission.

## Novelty and trust cautions

The `N = 1..7` values, classical angular bounds, area bound, and moment bound are known mathematics; formalizing them is not a claim of a new packing record. Leaps in Bounds' literature table is a source snapshot, not by itself a proof that every listed lower bound has a machine-checked proof. Decimal witnesses prove only their exact rounded upper bound. The 2026 entries and any claimed proof gaps must be cited to their sources and distinguished from this repository's Lean results. Keep numerical experiments, literature claims, and kernel-checked theorems in separate columns.

## Implementation log

- A portable external proof now lives in `research/LeapsCircleInCircleAngularDraft.lean`.
  It reuses the fixed Leaps snapshot's `CircleInCircleBasic` containment and disjointness lemmas,
  ports the finite angular-order and unequal-radius distance arguments without importing this
  library, and proves the actual external `RadicalLowerBound` types for N=4,6,7. The complete
  file compiles with `lake env lean` in the fixed external project after building
  `LeapsInBounds.Proofs.CircleInCircleBasic`; the file also requests a kernel axiom report for
  each certificate theorem. Commit `a6ae5665c5c18bafae09da57a4693987a29082e7` was checked out
  into an isolated worktree; the proof module was installed there and all three certificate YAML
  records passed the official structural and Lean ingestion checks. The repeatable procedure is
  `scripts/verify_leaps_circle_in_circle_certificates.sh`; it guards the snapshot SHA and only
  writes inside the supplied worktree. No external PR was opened.
- `eb2711a` completes the initial foundation audit, fixed external specification snapshot, and target ledger (P0).
- `3d4f297` starts P1 with `IsBallPacking`, `erodedRegion`, erosion monotonicity, and
  `isBallPacking_of_isSep` for arbitrary pseudometric spaces.
- P1 adds `isBallPacking_iff_isSep` in real normed additive groups,
  handling radius zero separately with Mathlib's positive-radius ball-disjointness theorem.
  The unequal-radius criterion is also exposed as
  `disjoint_ball_ball_iff_of_nonneg`: for nonnegative radii, disjointness is equivalent
  to either radius being zero or the center distance being at least their sum. The equal-radius
  packing/separation equivalence now reuses this lemma instead of duplicating its zero case.
  Erosion monotonicity, nonnegative-radius inclusion, packing restriction/relabeling/region/radius
  monotonicity, positive-radius injectivity, and isometry equivariance are also proved.
  Erosion closedness/compactness are proved for real normed additive groups by expressing erosion
  as the intersection of translates of `K`; positive scalar dilation commutes with erosion and
  scales the radius. `IsBallPacking.smul` proves the corresponding packing transport and radius
  scaling for positive dilations, and `IsBallPacking.isometryEquiv` transports packings under
  rigid isometries. P1.3 reuses Mathlib's `disjoint_ball_ball_iff` for unequal positive radii;
  the equal-radius equivalence also handles radius zero separately.
- The P1 module target and the full `LeanComputationalGeometry` root build pass under Mathlib
  v4.35.0. The full build used Mathlib's standard `lake exe cache get` artifacts and was run
  with an 8 GiB memory cap, no swap, and bounded CPU. The Axioms target also passes with the
  current public theorem audit.
- P2.1 now packages the existing compact maximin theorem as `maxSeparation` and proves attainment,
  nonnegativity, cardinality antitonicity, compact-region monotonicity, and isometry-equivalence
  invariance. `maxSeparation_pos_of_exists_injective` additionally proves strict positivity if
  the region contains `n` distinct points in a T0 pseudometric space. `maxSeparation_smul` proves
  positive dilation covariance in real normed spaces.
- P2.2 is implemented for `n ≥ 2` in real normed spaces, for compact nonempty closed `K` with
  nonempty complement. `packingClearance` is the minimum over center-to-complement inf-distance
  and half the minimum pair distance. Mathlib's `closedBall_infDist_compl_subset_closure` connects
  this score to closed-ball containment. `exists_optimal_ballPacking` attains the maximum over
  compact `K^n`; the radius-center feasible set is proved closed and compact using the resulting
  finite upper bound. For `n = 0`, every nonnegative radius is feasible and no finite maximum
  exists. For `n = 1`, the maximum boundary clearance is attained on compact nonempty `K`.
- P2.3 has a general homothety theorem for `n ≥ 2`: when a compact closed region has a positive
  attained maximum packing radius, the least positive scale whose dilation contains unit balls is
  the reciprocal of that radius. `maxPackingRadius_antitone` proves cardinality monotonicity.
  The origin-centered unit disk specialization is now explicit for `n ≥ 2`: a regular polygon of
  circumradius `1/2` proves the maximum equal-ball radius is positive;
  `unitDiskContainerScale` is its reciprocal, the feasibility iff theorem proves attainment, and
  the scale is monotone in `n`. For `n = 1`, `exists_unitDiskPacking_one_iff_scale` proves the
  exact threshold directly: the least dilation is `1`.
- P3.1's closed-ball containment criterion is proved for `r ≥ 0` in every nontrivial real normed
  space by constructing a radial unit direction.
- P3.2's unit-circle-in-circle condition is equivalent to `IsBallPacking` on an origin-centered
  closed ball: centers satisfy `‖xᵢ‖ ≤ R - 1`, and pairwise distances are at least `2`. The
  equivalence also handles `n = 0`; for `n ≥ 1`, it proves `R ≥ 1` separately.
- P3.3 defines `unitDiskMaxSeparation`, proves its positivity using explicit distinct points in
  the disk, and proves the exact threshold
  `∃ packing in radius R ↔ 1 + 2 / Dₙ ≤ R` for every `n ≥ 2` and real `R`. The proof first
  treats `R > 1` by the general maximin dilation theorem and derives `R > 1` from any feasible
  configuration, so the degenerate container case is covered as well.
- `unitDiskContainerScale_eq_circleInCircleOptimalRadius` identifies the reciprocal of the
  attained maximum equal-ball radius in the unit disk with `1 + 2 / Dₙ`. Equivalently, the
  theorem `unitDiskMaxPackingRadius_eq_maxSeparation_div_add_two` states that maximum radius
  directly as `Dₙ / (Dₙ + 2)`, connecting the two compact extremal formulations.
- P4.1 reuses Mathlib's `EuclideanSpace.volume_ball_fin_two` and closed-ball counterpart for
  `Point2D`, proves disk measurability, and derives zero area for every boundary circle.
- P4.2 has a finite area inequality for pairwise disjoint open disks contained in an arbitrary
  set. It is stated directly in `ℝ≥0∞`, so outer measure monotonicity makes container
  measurability and finite-measure assumptions unnecessary at this level. The direct
  `IsBallPacking.area_bound` bridge now derives it from closed-ball containment plus disjoint
  open interiors, and the circle-in-circle area theorem reuses this general result.
- `sum_pairwise_dist_sq_eq_second_moment` now states the second-moment identity directly over
  unordered index pairs `i < j`, reusing `sum_unordered_dist_sq` and the ordered-pair identity.
- P4.3 applies that theorem to circle-in-circle configurations, proves `n * π ≤ R² * π` in
  `ℝ≥0∞`, then cancels the positive factor `π` and obtains the real lower bound `R ≥ √n`.
  The computable corollaries `circleInCircle_integer_lower_bound_of_sq_le` and
  `circleInCircle_lower_bounds_22_to_36` turn natural-square comparisons into exact rational
  bounds, including `R ≥ 4` for `n = 22..36`, `R ≥ 5` for `25..36`, and `R ≥ 6` at `n = 36`.
  `circleInCircle_rational_lower_bound_of_sq_le` generalizes the conversion to `p/q`, and
  `circleInCircle_milli_lower_bound` proves a floor-to-thousandth lower bound using only
  `Nat.sqrt`; the N=22..36 rational values are tabulated in the target ledger.
- P4.4's ordered-pair identity is proved in any real inner-product space:
  `∑ᵢ∑ⱼ ‖xᵢ-xⱼ‖² = 2 * (n * ∑ᵢ‖xᵢ‖² - ‖∑ᵢxᵢ‖²)`. `sum_unordered_dist_sq` also proves this
  ordered sum is twice the sum over `i < j`, counting each unordered pair once. P4.5's general
  separation/moment inequality is proved directly from the ordered
  identity, and circle-in-circle specialization gives `R ≥ 1 + √(2(n - 1)/n)`.
  `moment_separation_bound_eq_of_boundary_centroid_equidistant` proves that a configuration whose
  points all lie on the radius-`ρ` boundary, whose centroid is zero, and whose pairwise distances
  are all `δ` attains equality. `dist_eq_of_sum_ordered_dist_sq_eq_lower_bound` extracts equality
  for each pair from equality in the finite sum. Consequently,
  `moment_separation_bound_eq_iff_boundary_centroid_equidistant` gives the full characterization:
  for `2 ≤ n`, nonnegative `δ, ρ`, pairwise separation at least `δ`, and norms bounded by `ρ`,
  equality in the scalar moment bound holds exactly when every point is on the boundary, the
  centroid is zero, and every distinct pair has distance `δ`.
- `no_four_equidistant_points_in_plane` and its restriction corollary
  `no_large_equidistant_configuration_in_plane` prove that a positive common distance cannot be
  realized by four or more planar points. The proof makes the dimension obstruction explicit via
  linear independence of the three difference vectors in `EuclideanSpace ℝ (Fin 2)`.
- P7's rational-certificate path is complete: `Certificate.lean` represents common-denominator integer coordinates and
  container radius, checks all containment and separation inequalities with exact integer
  decisions, and proves `checkCirclePacking_sound`. `Examples/Packing.lean` accepts valid and
  touching configurations, and rejects overlap/duplicate centers, wrong declared counts, zero
  denominators, radii below one, and centers outside the container. The standard-library Python
  converter handles rational `points` witnesses; its four unit tests pass. Regression cases
  read the actual N=1, N=2, and N=4 Leaps witness files copied from commit
  `a6ae5665c5c18bafae09da57a4693987a29082e7` into `tests/fixtures/`; SHA-256 comparison against
  the fixed checkout confirms byte-for-byte identity. The irrational N=4 radius is safely raised
  to `5/2`, while N=1 and N=2 use registered values. These records are converted to Lean checker
  input, then `scripts/check_circle_packing_witness_fixtures.py` runs `lake env lean` on generated
  `by decide` checks for all three, verifying that the actual rational coordinates pass the Lean
  checker. On commit `bd12a4b`, the converter suite was rerun (four tests passed) and the three
  pinned witness fixtures were accepted again by Lean's checker. The generated source is retained
  under ignored `.lake/`. Radical and decimal witness parsing are outside the rational-only
  converter and checker specified for this priority.
- P6 is complete for `N = 1..7`. `exists_circleInCirclePacking_one_iff` proves threshold `1`,
  `exists_circleInCirclePacking_two_iff` proves `2`, and
  `exists_circleInCirclePacking_three_iff` proves `1 + 2/√3`. Commit `86e8766` adds
  `exists_circleInCirclePacking_four_iff`, proving threshold `1 + √2` with the square vertex
  construction and the P5.5 lower bound. Commit `7c3f981` adds the regular pentagon theorem with
  exact trigonometric coordinates and the P5.5 lower bound. Commits `3689057` and `1b19bd1` prove
  the regular-hexagon threshold `3` for six disks and the center-plus-hexagon threshold `3` for
  seven. Each equivalence includes both a lower bound for every real `R` and an attaining
  configuration. `smallCirclePackingOptimalRadius` packages the seven exact values, and
  `exists_circleInCirclePacking_iff_smallCirclePackingOptimalRadius` gives one threshold
  equivalence for all `1 ≤ n ≤ 7` and every real `R`, matching the uniform form requested in P6.4.
- P6.1's reusable regular-polygon construction is now in `RegularPolygon.lean`: vertices are
  defined by exact trigonometric coordinates, their norms are proved to equal the chosen radius,
  and the minimum pairwise distance is exactly `2ρ sin (π/n)` for every `n ≥ 2`. The lower bound
  applies to all distinct vertices, and equality is witnessed by adjacent vertices.
  `regularPolygon_minimum_distance_isometry` transfers both facts under every linear isometry,
  covering rotations and reflections.
- P8 has a local fixed-snapshot interface mirror in `LeapsInBounds.lean`. It reproduces the
  `Plane`, `IsPacking`, `LowerBound`, `UpperBound`, and `radical` expressions from Leaps in Bounds
  commit `a6ae5665c5c18bafae09da57a4693987a29082e7`, proves the packing-predicate bridge for
  nonempty configurations, and supplies plain lower- and upper-bound theorems for every
  `n = 1..7`. The `n = 4,6,7` theorems also have the requested Radical forms. For `n = 5`,
  the exact trigonometric threshold is exposed through plain bounds because the fixed radical
  syntax is a sum of rational multiples of square roots and no conversion was established.
  `research/LeapsInBoundsCompatCheck.lean` was run against the actual imported Leaps statements at
  the fixed SHA with Lean/Mathlib `v4.36.0`; `IsPacking`, `LowerBound`, `UpperBound`, `radical`,
  and both `RadicalBound` definitions all match their mirrors by `rfl`. The external statement
  modules and this identity check build in that environment. The main library remains on
  `v4.35.0` for sibling compatibility and intentionally does not add Leaps as a dependency.
  Two cold full `lake build` attempts at the fixed external SHA were terminated by the systemd
  scope's OOM-kill at the mandated 8 GiB memory cap; CPU affinity alone did not avoid it. After
  fetching the pinned Mathlib cache, all 139 external library source modules were built one target
  at a time under the same cap, followed by the ordinary default-target `lake build` on 2026-12-04.
  That final full build succeeded (18,528 jobs, exit code 0). It emitted existing warnings in the
  external source, including unused simp arguments, deprecated syntax, and module-system import
  notices; no external source files were changed. The fixed-SHA statement identity checks and full
  external project build are now both verified.
- P9's exact rational area-bound corollary is `circleInCircle_natSqrt_lower_bound`, which rounds
  `√n` down to `Nat.sqrt n` without trusting floating-point computation. The example layer proves
  uniform consequences `R ≥ 4` for `n ≥ 22`, `R ≥ 5` for `n ≥ 25`, and `R ≥ 6` for `n ≥ 36`.
  These give a uniform rational lower bound for every `n = 22..36`; the per-size ledger below
  compares them with the registered upper constructions and records that no lower row is present
  in the pinned registry.
- P9.1 now has a per-size N=8..36 ledger in `CIRCLE_IN_CIRCLE_TARGETS.md`, with the pinned
  registered lower/upper entries, best-known construction values, review-evidence category,
  strongest formal general lower bound, local Lean status, and a concrete remaining question for
  every N. This is a registry-and-source-metadata audit; the targeted primary-source audit of
  classical proof evidence for N=8..14 and N=19 is now recorded with access and attribution limits.
  The targeted source-origin audit for N=21..36 now checks the cited Reis, Graham et al., and
  Lubachevsky–Graham material: these are construction/search reports, not circle-container lower
  proofs. A broader audit of competing literature and the N=15..20 proof materials remains open
  and is not represented as complete. The audit also caught and excluded square-container
  optimality results that can be mistaken for circle-container results.
- The lower-bound comparison for the general formal inequalities is now recorded in
  `CIRCLE_IN_CIRCLE_TARGETS.md`: the strongest is the angular expression through `n = 5`, `3`
  for `n = 6..9`, and `√n` for `n ≥ 10`. The fixed CSV's registered lower rows remain stronger
  for many `n = 8..21`; no lower rows are registered for `n = 22..36`. The same ledger records
  the public 2026 computer-assisted prepublication claims for `n = 15,16,17,18,20` separately
  from peer-reviewed results and from Lean verification. The per-size comparison is complete at
  the pinned-registry level; targeted source audits for N=8..14,19 and N=21..36 now clarify the
  available proof and construction evidence. The full P9 methods review and a broader audit of
  competing literature remain in progress.
- `CIRCLE_IN_CIRCLE_TARGETS.md` now classifies N=8..36 in ranges: registered classical matching
  bounds at 8..14 and 19; public but not independently peer-review-verified computer-assisted
  claims at 15..18 and 20; a remaining registered lower/upper gap at 21; and upper constructions
  without a registered lower row at 22..36. This is explicitly a source audit, not a claim that
  absent registry entries prove the mathematical literature has no result.
- At source-audit commit `43e22275620bf2194a79cc1405e6dc72640212d0`, the full local `lake build`
  passed (9,203 jobs), the explicit `LeanComputationalGeometry.Axioms` target passed (9,202 jobs),
  all four rational-witness converter tests passed, and the three pinned Leaps point witnesses
  were accepted by generated Lean `decide` checks. The four-library joint check at the same source
  revision passed all 9,401 jobs, including `Joint.Axioms`, `JointWorld.Axioms`, and rejection of
  its deliberate false-proposition probe. All commands ran under the repository's 8 GiB, no-swap,
  400% CPU resource scope; the joint check confirmed the shared Lean and Mathlib pins.
- The P9.3 methods assessment now prioritizes Oler's finite packing inequality. For center
  separation `2` in a compact convex region `C`, it would give
  `n ≤ Area(C)/(2√3) + Perimeter(C)/4 + 1`; on the radius-`R−1` center disk this has the right
  asymptotic density constant and an explicit perimeter correction. Formalizing the planar
  perimeter inequality is a new prerequisite. Delaunay, clipped Voronoi, contact-graph, Pirl-style
  radial/angular, interval-certificate, and SDP/SOS routes are assessed with their boundary and
  certificate costs in `CIRCLE_IN_CIRCLE_TARGETS.md`.
- P5.1 is implemented in `AngularOrder.lean`: `Point2D.toComplex` bridges coordinates to `ℂ`,
  `Point2D.norm_toComplex` preserves the Euclidean norm, and `Point2D.exists_polar` gives a
  positive-radius polar representation for nonzero points. `Point2D.arg_div_coe_angle` connects
  the oriented difference to Mathlib's circle-valued angle. `Point2D.angle_eq_abs_arg_div` proves
  that the usual non-oriented angle is the absolute value of that argument difference.
- P5.2 is complete for nonzero directions. `angularOrder` sorts `(normalized argument, original
  index)`, preserving repeated directions and every source index. The list of cyclic gaps sums to
  `2π`, and `exists_distinctIndices_angle_le_average` gives distinct nonzero points with usual
  angle at most `2π/n`. The proof covers both linear gaps and the cut-crossing gap; endpoint
  distinctness follows from nodup rather than an assumption that all arguments differ.
- P5.3 is complete in `RadialDistance.lean`: `norm_sub_le_radial_angle_bound` proves the stated
  unequal-radius maximum estimate in every real inner-product space, including configurations
  with the origin. `dist_eq_two_mul_radius_sin_half_angle` additionally gives equality for
  equal-norm vectors.
- P5.4 is implemented as `exists_pair_dist_le_of_ball`: for any `n ≥ 2` points in a radius-`ρ`
  disk, some distinct pair has distance at most `ρ * max 1 (2 * sin (π/n))`. The proof handles
  the origin directly and otherwise combines P5.2 with P5.3.
- Commit `8bee454` completes that connection in `CircleInCircleAngularBound.lean`:
  `unitDiskMaxSeparation_le_angularBound` bounds the attained maximin separation and
  `exists_circleInCirclePacking_angular_lower_bound` proves, for every `n ≥ 2`,
  `1 + 2 / max 1 (2 * sin (π/n)) ≤ R` whenever such a packing exists. The special-case
  simplifications were added in commit `d26b6fe`: `circleInCircle_chord_lower_bound` gives
  `1 + 1 / sin (π/n) ≤ R` for `2 ≤ n ≤ 6`, and `circleInCircle_three_lower_bound` gives
  `3 ≤ R` for `n ≥ 6`. Thus the angular lower-bound chain P5.1–P5.5 is complete. P6's upper
  constructions and exact global optimality for `n = 1..7` are also now complete as recorded
  above.
- After adding the full equality characterization
  `moment_separation_bound_eq_iff_boundary_centroid_equidistant`, its pointwise helper
  `dist_eq_of_sum_ordered_dist_sq_eq_lower_bound`, the conditional characterization, and the
  planar equidistance obstruction, the standalone `MomentBound.lean` compile and
  `lake build LeanComputationalGeometry.Extremal.Packing.MomentBound
  LeanComputationalGeometry.Axioms` both passed (9,202 jobs). The four-library
  `scripts/joint_check.sh` also passed (9,387 jobs). The four libraries still share the same
  `v4.35.0` / Mathlib pin; their common plane, space, sphere, and `JointWorld` checks passed.
- At commit `9e306dc`, the current four-library joint check was rerun with the configured
  `LeanSpatialStatistics` path. All pins matched (`leanprover/lean4:v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`); the complete joint build finished with exit code
  zero (9,387 jobs), including `Joint.Axioms`, `JointWorld.Axioms`, and the script's deliberately
  false proposition rejection probe. After adding the explicit duplicate-center negative case,
  `lake build LeanComputationalGeometry.Examples.Packing LeanComputationalGeometry.Axioms` also
  passed (9,202 jobs). The pinned Leaps witness converter suite passes four tests, and its three
  real-witness Lean integration examples are accepted by `decide`.
- After the exact small-`n` threshold aggregator and rational thousandth-bound additions, the
  four-library joint check was rerun from `LeanComputationalGeometry.codex` at
  `5c9f2eb65e1971695b6bc9425e65888d1c698abd`. `LeanGeodesy.codex`, `LeanGeospatial.codex`,
  `LeanSpatialStatistics`, and this checkout all matched Lean `v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. `Joint`, `Joint.Axioms`, `JointWorld`, and
  `JointWorld.Axioms` built successfully (9,401 jobs), and the deliberately false proposition
  was rejected. The run used the required 8 GiB memory, no-swap, 400% CPU scope and retained its
  generated project under the ignored `.lake/joint-check-post-milli-20261204/` path.
- At commit `d8c9055302ebccb008fcaa477c0369d584996c0d`, the four-library joint check was rerun
  after the direct formula for `unitDiskMaxPackingRadius`. All libraries again matched Lean
  `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. `Joint`, `Joint.Axioms`,
  `JointWorld`, and `JointWorld.Axioms` built successfully (9,403 jobs), and the deliberately
  false proposition was rejected. The bounded run retained its generated project under the
  ignored `.lake/joint-check-d8c9055/` path.
- At commit `06e3e24`, after adding geometric Heron and triangle-local Oler results, the four-
  library check again matched Lean `v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. The build passed all 9,403 jobs, including both
  joint axiom audits, and the false proposition was rejected. The generated project is retained
  under `.lake/joint-check-06e3e24/`.
- At commit `8de8391`, after adding the strictly convex thin-trapezoid example, the four-library
  check again matched Lean `v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. All 9,403 jobs passed, both joint axiom audits
  succeeded, and the false proposition was rejected. The generated project is retained under
  `.lake/joint-check-8de8391/`.
- Oler proof progress: `Extremal/Packing/Oler.lean` now contains
  `pi_div_three_le_angle_of_longest_side`, reusing Mathlib's triangle side-angle order and angle
  sum, `heron_identity_of_orient`, which proves Heron's formula from Euclidean distance and the
  orientation determinant, and `oler_triangle_inequality_of_points`, which applies the
  ordered-side local triangle estimate to actual point triangles. The algebraic
  `oler_triangle_inequality_of_heron` remains as its reusable core. The module also proves
  `oler_quadrilateral_inequality_of_area_lower_bound`, the side-length
  algebra in the quadrilateral case. `sin_pi_div_three_le_of_two_angles` derives both sine bounds
  directly from the lower bounds on two angles and their sum; `oler_quadrilateral_inequality_of_angle_data`
  now combines them with the two-triangle area formula and side-length algebra.
  `oler_quadrilateral_inequality_of_diagonal_data` also derives its angle lower bounds from a
  longest-diagonal hypothesis in both nondegenerate triangles. These results are imported by the
  packing umbrella and included in `Axioms.lean`. `oler_choose_angle_pair_of_two_triangle_sums`
  records the arithmetic selection: from the two triangle angle sums, one of the two opposite-angle
  pairs sums to at most `π`. The signed double-area compatibility of both
  diagonal splits is now proved as `orient_sum_eq_of_quadrilateral_diagonal`; connecting its signs
  to positive sine-area formulas is now proved under nonnegative triangle
  orientations, including the equality of the two diagonal decompositions and
  the signed-area quadrilateral estimate. A concrete unit-square example in
  `Examples/Packing.lean` checks the two-triangulation identity. The new
  `OlerPolygon.lean` bridge derives all four required triangle orientations from
  `RawPolygon.StrictlyConvex` for the ordered four-vertex ring, with a unit-square
  regression example. `quadrilateral_opposite_angle_sum_choice` now turns the
  triangle angle-sum choice into a bound on one of the actual opposite interior-angle
  pairs, using Mathlib's angle triangle inequality for the alternate diagonal.
  `oler_local_estimate_of_both_diagonals_longest` combines the branches into a local perimeter
  estimate when both diagonals dominate every side. The new
  `oler_local_estimate_of_selected_diagonal` weakens this to one selected diagonal dominating
  every side, together with the matching opposite-angle sum bound. This condition is still not
  established for general packed convex quadrilaterals. The local proof beyond this condition and
  the finite simplicial-complex/Euler count, perimeter interface, and disk specialization remain
  open. `Examples/Packing.lean` applies the new geometric triangle theorem to a rational 3-4-5
  triangle. It also exhibits a strictly convex rational trapezoid whose diagonals are both shorter
than its longest side, ruling out an unsupported generic longest-diagonal shortcut. A further
exact example proves every side is at least `1` while the perimeter exceeds `4 A / √3 + 2`; the
quadrilateral perimeter estimate therefore requires its local hypotheses. The target build
including `Axioms.lean` passes all 9,204 jobs. No global Oler bound is claimed.
- The integrated Oler estimate now has a concrete unit-square application in `Examples/Packing.lean`.
  The four converter unit tests pass, and `scripts/check_circle_packing_witness_fixtures.py`
  again accepted the pinned N=1, N=2, and rationally raised N=4 witnesses through Lean's checker.
- At pre-change HEAD `3cc1de7`, the thin-trapezoid counterexample to the unrestricted quadrilateral
  perimeter estimate passed the target example check and `lake build LeanComputationalGeometry.Axioms`
  (9,204 jobs). The four-library check with `LeanGeodesy.codex`, `LeanGeospatial.codex`,
  `LeanSpatialStatistics`, and this checkout passed all 9,403 jobs, both joint axiom audits, and
  rejected the deliberate false proposition. The generated project is retained under
  `.lake/joint-check-perimeter-counterexample/`.
- At pre-change HEAD `90082b2`, the direct `IsBallPacking.area_bound` bridge and its use by the
  circle-in-circle area theorem passed the focused `AreaBound`, `CircleInCircleReduction`, and
  `Axioms` build (9,204 jobs), followed by the full root build (9,205 jobs). The four-library
  joint check with `LeanGeodesy.codex`, `LeanGeospatial.codex`, `LeanSpatialStatistics`, and this
  checkout passed all 9,403 jobs, both joint axiom audits, and rejection of the false proposition.
  All projects matched Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`;
  generated files remain under `.lake/joint-check-packing-area-api/`.
- At `787f7f510052c5e8f2da96bb73af3d85736c4db9`, the full root build passed (9,204 jobs).
  The four-library joint check was rerun with `LeanGeodesy.codex`, `LeanGeospatial.codex`,
  `LeanSpatialStatistics`, and this checkout; all pinned Lean/Mathlib versions matched, the
  `Joint`, `Joint.Axioms`, `JointWorld`, and `JointWorld.Axioms` targets passed (9,402 jobs), and
  the script rejected its deliberately false proposition. The bounded run used the prescribed
  8 GiB/no-swap/400% CPU scope and the generated project is under the ignored
  `.lake/joint-check-followup-787f7f5/` directory.
- At `0cdac1262b0615db980195c421878d1bacf4ab0b`, the full four-library joint check passed again:
  all pins matched Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`,
  `Joint`, `Joint.Axioms`, `JointWorld`, and `JointWorld.Axioms` built successfully (9,403 jobs),
  and the deliberately false proposition was rejected. The run used the required bounded scope and
  its generated project is under ignored `.lake/joint-check-0cdac12/`.
- At commit `1869c9d`, `PlanarSimplicialComplex.incidentTriangles_card_le_two` was added. It
  selects each triangle's unique third vertex, derives pairwise opposite orientation labels from
  exact face intersections, and proves the at-most-two incidence bound using the existing finite
  sign lemma. The theorem is registered in `Axioms.lean`; the focused module build and axiom audit
  passed, followed by the full root build (9,206 jobs). The four-library check also passed all
  9,404 jobs, including `Joint.Axioms`, `JointWorld.Axioms`, and rejection of the deliberately
  false proposition. The check matched Lean `v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`; it required `LEAN_NUM_THREADS=1` under the required
  8 GiB/no-swap/400% CPU scope to avoid an earlier OOM-killed run.
- The follow-on `finite_planarSimplicialComplex` theorem proves that a fixed finite indexed point
  configuration admits only finitely many planar simplicial-complex structures, via injectivity
  of the face-set projection. `edgeLength` defines an unordered edge's length by half the ordered
  pair sum and `edgeLength_eq_dist` proves it is the endpoint distance for two-element faces;
  `edgeLengthSum` sums over all edges. `exists_min_edgeLengthSum` then attains the minimum among
  complexes with the same vertex indices and geometric realization. The finiteness and edge
  incidence and minimum results have axiom guards. The focused module build and axiom audit,
  full root build (9,206 jobs), and four-library joint check (9,404 jobs) passed, including both
  joint axiom audits and rejection of the false proposition. All pins matched Lean `v4.35.0` and
  Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; `LEAN_NUM_THREADS=1` was used under the
  required resource scope.
- A4's finite extremal choice is now captured by
  `PlanarSimplicialComplex.exists_longest_edge`: every nonempty edge set has an edge whose length
  bounds all others. `exists_face_vertices_of_incidentTriangle` extracts the edge endpoints and
  third vertex; `exists_two_incident_face_vertices` proves distinct third vertices with opposite
  orientation when there are exactly two incident faces. Their public axiom guards passed, along
  with focused and full root builds (9,206 jobs) and the four-library joint check (9,404 jobs,
  both joint axiom audits, false proposition rejection). Convexity of the union, edge-flip
  validity, and the minimality comparison between diagonals remain.
- `Distance.lean` now proves the polarization identity `two_mul_dot_sub_sub` and the reusable
  `dot_sub_endpoint_strict_between`: when a point is distinct from both endpoints and is at most
  the endpoint distance from each, its dot-product coordinate along the edge lies strictly inside
  the endpoint interval. This is the projection-coordinate step needed to show that the third
  vertices in A4 lie over the relative interior of a longest shared edge. Both public theorems
  are included in `Axioms.lean`; the focused module and axiom audit, plus the full root build,
  passed (9,205 jobs). The lemma has not yet been connected to the two incident faces, and no
  convexity or edge-flip result is claimed.
- `PlanarSimplicialComplex.edgeLength_pair_eq_dist` gives the exact distance for a specified
  two-vertex edge. `triangle_outer_sides_le_of_longest_edge` now uses face closure and the
  extremal-edge hypothesis to bound both non-shared sides of any incident triangle by the selected
  edge length. Both theorem guards pass in `Axioms.lean`, and the full root build including the
  audit and examples passed (9,205 jobs). Applying the projection-coordinate bounds simultaneously
  to two faces, and proving convexity and the valid edge flip, remain to be done.
- `PlanarSimplicialComplex.two_incident_third_vertices_project_between` now combines the two-face
  incidence extraction, longest-edge outer-side bounds, injectivity of the point configuration,
  and the distance polarization lemma. For an edge with exactly two incident faces, it proves
  both third vertices project strictly between the selected edge endpoints and retains their
  opposite-side orientation condition. Its axiom guard and the full root build (9,205 jobs,
  including `Axioms.lean` and examples) pass. Proving that these facts imply strict convexity of
  the union and then defining a valid edge flip remain open.
- `orient_mul_sqDist_eq_projected_det` expresses any triangle orientation as the determinant in
  coordinates given by projection along a baseline and signed area from that baseline, scaled by
  the squared baseline length. This algebraic bridge is registered in `Axioms.lean`; the full root
  build including the audit and examples passed (9,205 jobs). It provides the coordinate identity
  for converting the strict projection and opposite-side facts from the preceding A4 lemmas into
  the eight orientation inequalities needed by `RawPolygon.StrictlyConvex`.
- A4 now reaches the strict-convexity step. `olerQuadrilateralRing_strictlyConvex_of_projection_bounds`
  proves that two points on opposite sides of a nondegenerate baseline, each projecting strictly
  inside its segment, form a strictly convex ring in the order `A,D,B,C`. The specialization
  `PlanarSimplicialComplex.exists_strictlyConvex_incidentQuadrilateral` connects this to the
  two-face longest-edge data, swapping the third vertices when needed to orient the ring. A
  worked rational example is in `Examples/Packing.lean`. The public axiom audit and full root build
  passed (9,205 jobs). The four-library check matched Lean `v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`, built `Joint`, both joint axiom audits, `JointWorld`,
  and its axiom audit (9,404 jobs), and rejected its deliberately false proposition. A4's edge
  flip, diagonal minimality contradiction, and deletion induction remain incomplete.
- On 2026-12-04, the completed `.lake/joint-check-1869c9d` scratch project was removed, reclaiming
  about 7.4 GiB while preserving the shared `.lake/build` symlink and package caches. Historical
  `.lake/joint-check-*` paths above describe where earlier checks generated their files; they are
  not retained build artifacts. The latest four-library run used an external `.cache` workdir and
  removed that workdir after verification; its log is at `/home/yuiseki/.cache/lcg-jointcheck-a4convex-20261204/joint-check.log`.
- At `88495853dbf3fb7b1feb626147828af9bd6ef89a`, the two-face local estimate now also returns
  strict convexity of the incident quadrilateral and proves its alternate diagonal is not already
  an edge. `OlerComplex`, `Axioms`, and the full root build passed (9,207 jobs). On the fixed
  Leaps snapshot, the official structural check and Lean ingestion passed for N=4,6,7 (`3 of 3`);
  the full external build passed (18,530 jobs), and each imported certificate theorem reports
  only `[propext, Classical.choice, Quot.sound]`. The four-library check passed all 9,405 jobs,
  both joint axiom audits, and rejection of the deliberately false proposition. The valid global
  edge-flip construction and Oler induction remain unfinished; this verification does not claim
  the global inequality.
- The reusable lemma `PlanarSimplicialComplex.not_subset_face_of_not_edge` now makes explicit
  that a missing two-vertex edge cannot occur as a subset of any existing face, by downward
  closure. The Oler two-face local estimate carries this fact for the alternate diagonal alongside
  strict convexity and edge non-membership. Its focused module build and the full `Axioms` target
  (9,206 jobs) passed; the axiom guard reports only `[propext, Classical.choice, Quot.sound]`.
  This supplies the face-closure side condition for inserting the flipped diagonal, while the
  geometric intersection conditions with retained faces and the resulting global induction remain
  open.
- The next edge-flip bridge is now formalized: deleting the two faces leaves no face containing
  the removed diagonal, and if neither diagonal is contained in a retained face, that face shares
  at most two of the quadrilateral's four vertices. The generic four-vertex cardinality lemma and
  its specialization to `deleteInteriorEdgePair` pass the focused `SimplicialComplex` and
  `OlerComplex` builds; the full `Axioms` target passes (9,206 jobs) with all three new public
  declarations guarded to `[propext, Classical.choice, Quot.sound]`. The remaining geometric task
  is to show each retained face meets each new triangle exactly in the common boundary face.

- At `d52189f`, the A4 flip is now used with the constrained minimum of edge-length sum that
  preserves vertex indices, realization, edge count, area, perimeter, and Euler characteristic.
  The incidence-two local Oler estimate and its deletion step no longer assume a diagonal-length
  comparison: they derive it from that minimum and the existing strict-convexity/non-edge lemmas.
  `OlerComplex` and the full axiom-audit build passed (9,206 jobs).
- At `ef6deda`, `PlanarSimplicialComplex.oler_global_bound` proves the Folkman–Graham inequality
  for every finite planar simplicial complex whose vertices are pairwise 1-separated:
  `(K.vertices.card : ℝ) ≤ K.olerFunctional`, where the functional is
  `(2 / √3) * area + perimeter / 2 + χ`. Its strong induction handles zero-, one-, and two-face
  edge incidence, and the two-face case re-runs the invariant-constrained minimization. The focused
  module and full `Axioms` target passed (9,206 jobs); its axiom guard is limited to the standard
  three axioms. At `793deaa`, `exists_planarComplex_of_generalPositionTriangulation` reuses the
  existing face-to-face triangulation and preserves the full vertex set and convex-hull realization
  under `NoThreeCollinear`. `triangles_ofTriangleFamily` and `area_ofTriangleFamily` expose the
  carrier faces and area sum; at `2895beb`, disjoint triangle interiors show the carrier map is
  injective, proving the complex area equals the convex-hull measure. At `b7619c5` and `e6f58a9`,
  `exists_generalPosition_oler_complex_bound` derives
  `n ≤ (2/√3) * Area(conv hull) + K.perimeter/2 + K.eulerCharacteristic` for separated
  general-position points. The perimeter/Euler boundary identities, degenerate configurations, and
  disk specialization remain open; this is not yet a numeric circle-packing bound. At `e52961b`,
  `perimeter_eq_sum_singleIncidentEdges` reduces the weighted complex perimeter, when every edge is
  incident to a triangle, to the sum of lengths of edges incident to exactly one triangle.
  `incidentTriangles_nonempty_ofTriangleFamily` proves the premise for the complexes built from
  triangle carriers, and `perimeter_ofTriangleFamily_eq_boundaryEdgeSum` exposes this finite edge
  sum as part of the convex-hull triangulation result at `899f382`. Matching those edges and their
  length sum with the convex-hull boundary remains the next geometric step.
- At `a890d24`, the general-position hull complex also carries the triangulation count
  `F + h + 2 = 2n` and the incidence identity `2E = 3F + B`, where `B` is the number of
  one-triangle edges. `card_edges_subset_triangle_eq_three` and
  `sum_incidentTriangle_card_eq_three_mul_triangles` provide the finite double count; all new
  public results are guarded to the standard three axioms. At `c4b3baa`,
  `eulerCharacteristic_eq_one_of_triangulation_counts` proves `χ = 1` from those two counts and
  the remaining geometric fact `B = h`. The boundary-edge count is not yet proved.
- At `c4b3baa`, the full root build succeeded (9,207 jobs) and the four-library joint check passed
  all 9,405 jobs, including both joint axiom audits and the deliberate false-proposition rejection.
  The fixed external Leaps snapshot `a6ae5665c5c18bafae09da57a4693987a29082e7` was also rechecked
  earlier: official ingestion reported `Lean: 3 of 3 ok` and `3 of 3 certificates passed` for N=4,6,7.

## Current continuation status (2026-12-05)

The edge-flip and strong edge-count induction have since been completed in
`PlanarSimplicialComplex.oler_global_bound`. The unresolved connection is now
the convex-hull specialization, not the abstract simplicial-complex inequality.
For the general-position hull complex, the existing results give the triangle
count `F + h + 2 = 2n` and incidence identity `2E = 3F + B`. At `4b1abe4`,
`boundaryEdge_count_eq_of_eulerCharacteristic_eq_one` proves that `χ = 1`
implies `B = h`; the forward arithmetic implication is also available. The
geometric proof of `χ = 1` (or directly `B = h`) and the identification of the
boundary-edge length sum with convex-hull perimeter remain open.

At `73bb074`, `edge_subset_face_of_mem_segment` showed that any face meeting the
relative interior of an edge must contain both endpoints, using the existing
geometric-intersection axiom. This continuation adds a finite-face neighborhood
lemma and explicit points on both sides of an edge line. Together they prove
`exists_incidentTriangles_on_opposite_sides_of_interior_midpoint`: when an edge
midpoint lies in the interior of a complex realization, there are incident
triangles on both strict sides. The focused module build and axiom audit pass.
`incidentTriangles_card_eq_two_of_interior_midpoint` now turns this into an exact
incidence count, using the existing upper bound of two incident triangles.
`midpoint_mem_frontier_of_singleIncidentEdge` gives the complementary boundary
test: for a complex realizing the convex hull, every edge with incidence one has
its midpoint on the topological frontier. The converse and the edge-length sum
identity with the hull polygon perimeter are still open.
`incidentTriangles_card_eq_one_of_supportingEdge` proves that any non-isolated
edge lying on a supporting line of the entire realization has exactly one
incident triangle, by combining the common-edge opposite-orientation theorem
with the supporting half-plane condition. The hull-chain enumeration now
supplies those half-planes for all consecutive sides; proving that each such
side occurs in the triangulation remains open.
The hull-chain theorem now also returns that its selected vertices have the
same convex hull as the input configuration. `StrictlyConvexSeq.left_of_consecutive_edge`
and `PlanarSimplicialComplex.hullChain_internal_edge_supports_configuration`
prove that every nonclosing consecutive side in the resulting strict convex
enumeration supports all input points. `StrictlyConvexSeq.left_of_closing_edge`
and `PlanarSimplicialComplex.hullChain_closing_edge_supports_configuration`
now establish the same support property for the cyclic closing side. The new
`PlanarSimplicialComplex.edge_mem_of_supporting_midpoint` proves the local
bridge: in a full convex-hull realization, a supported segment with no third
collinear input point is an edge, using the simplicial face axiom and the
supporting-face lemma. `PlanarSimplicialComplex.hullChain_edges_mem` combines
both support proofs in one enumeration and proves that every consecutive and
cyclic closing side is an edge of the triangulation. Given the existing
non-isolated-edge condition, it also proves that every hull side has exactly
one incident triangle. `singleIncidentEdge_is_hullSide` proves the converse,
and `perimeter_eq_hullChain_sideLengthSum` identifies the complex perimeter
with the cyclic hull-side length sum. The triangulation counts then give Euler
characteristic one in `exists_generalPosition_hullComplex_boundaryData`.
The flip construction and the full Folkman–Graham induction are now in place:
`oler_global_bound` proves the functional inequality for finite complexes,
including holes, isolated faces, and disconnected components. A
general-position triangulation gives the convex-hull area term. The latest
extension removes the general-position assumption for disk bounds by expanding
and perturbing the configuration and then taking a limit. The circle packing
specialization and exact rational radius thresholds for 22–36 now follow.
The remaining Oler gap is the requested direct convex-hull specialization for
arbitrary (including degenerate) finite point sets, with its perimeter and
Euler characteristic identified without a general-position assumption.
`generalPosition_oler_bound_by_hull_sides` now exposes the classical
general-position result directly as `n ≤ (2/√3) Area(conv X) + P(conv X)/2 + 1`,
where `P(conv X)` is represented by the proved cyclic hull-side length sum.
`convexHull_range_mutually_in_cthickening_of_pointwise_close` proves that
pointwise-close configurations have convex hulls inside one another's closed
thickenings. This is the set convergence needed for the perturbation argument.
`strictlyConvexSeq_perimeter_eq_integral_width` provides the perimeter formula
for strict convex hull chains, and
`strictlyConvexSeq_perimeter_abs_sub_le_of_pointwise_close` bounds perimeter
change by `2π ε` when corresponding vertices move by at most `ε`. Extending
`generalPosition_hullSideLengthSum_abs_sub_le_of_pointwise_close` extends the
perimeter estimate to general-position configurations even when their hull
vertex chains differ. This settles the perimeter-continuity part of the
perturbation route. Continuity of convex-hull area under pointwise perturbation,
and the direct degenerate convex-hull inequality that depends on it, still need
work.

The Oler algebraic circle step is now formalized independently of that missing
geometry. `oler_disk_radius_lower_bound` inverts
`n ≤ πρ²/(2√3) + πρ/2 + 1` to an explicit square-root lower bound for the
center radius `ρ`; `oler_unit_disk_container_radius_lower_bound` gives its
container-radius form. `oler_disk_radius_gt_of_threshold` and its container
variant convert any exact rational threshold into a strict lower bound.

At `55b3667`, `olerRationalCenterThreshold` records rational center-radius
thresholds for `n = 22,…,36`. The theorem
`oler_rational_center_threshold_lt` verifies each threshold using exact
rational arithmetic and certified bounds on π and √3. The geometric disk
estimate is now proved for arbitrary configurations by `oler_bound_in_disk`,
and `oler_unit_circle_packing_radius_gt_rational_threshold` applies these
thresholds unconditionally to unit-circle packings:

| n | center radius `ρ` | container radius `R` |
|---:|---:|---:|
| 22 | `> 3.9` | `> 4.9` |
| 23 | `> 4.0` | `> 5.0` |
| 24 | `> 4.2` | `> 5.2` |
| 25 | `> 4.3` | `> 5.3` |
| 26 | `> 4.4` | `> 5.4` |
| 27 | `> 4.5` | `> 5.5` |
| 28 | `> 4.6` | `> 5.6` |
| 29 | `> 4.7` | `> 5.7` |
| 30 | `> 4.8` | `> 5.8` |
| 31 | `> 4.9` | `> 5.9` |
| 32 | `> 4.9` | `> 5.9` |
| 33 | `> 5.0` | `> 6.0` |
| 34 | `> 5.1` | `> 6.1` |
| 35 | `> 5.2` | `> 6.2` |
| 36 | `> 5.3` | `> 6.3` |

The Oler module and axiom audit pass. The full root build passed with 9,207
jobs, and the four-library joint project including `JointWorld` passed with
9,391 jobs at the current code. The fixed Leaps snapshot's N=4,6,7
ingestion was re-run in this continuation segment using its existing `.venv`
Python because system `python3` lacks `truststore`. With
`LEAPS_PYTHON=../leaps-in-bounds.integration-a6ae/.venv/bin/python`, the
official structural check reported all three as pending new certificates, and
the official verification process reported `Lean: 3 of 3 ok` and
`3 of 3 certificates passed` at snapshot
`a6ae5665c5c18bafae09da57a4693987a29082e7`. The generated proof and three YAML
files remain untracked in that isolated snapshot worktree; no PR was submitted.
