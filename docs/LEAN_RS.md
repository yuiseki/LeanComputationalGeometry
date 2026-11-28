# Toward Rust with lean-rs

This note records what [lean-rs](https://github.com/conao3/lean-rs) compiles
from LeanComputationalGeometry (`Exact.lean`, `ExactPolygon.lean`,
`ExactEarClip.lean`), which theorems connect the generated Rust functions to
geometry over the real plane, and why the real-valued layer itself stays out.
There is no generated Rust code inside this repository, and CI does not run
lean-rs.

## What lean-rs does, and what it guarantees

lean-rs compiles the IR that Lean's compiler produces for a module
(`Lean.Compiler.IR`) to Rust source that mirrors Lean's C backend
(`lean-rust module generate`, or `lean-rust project generate` for a whole
Lake package; `lean!` embeds Lean source in a Rust file). Theorems are not
compiled; they have no IR. What carries over is this: a generated function
computes what the Lean definition computes, so the theorems proved about that
definition describe the values the Rust function returns. That rests on
lean-rs itself (tested against Lean's C backend, not proved), on Lean's
compiler, and on the Rust caller establishing each theorem's hypotheses.

A definition becomes a public Rust function only if every argument and the
result have a Rust type: `Bool` and `Decidable p`, `Nat`, `Int`, fixed-width
integers, `Float`, `Char`, `String`, `List`, `Array`, `Option`, `Except`,
products, `Fin n` with `n` reducing to a literal, and structures and inductive
types built from these. lean-rs skips, with a reason, a definition that has no
IR (`noncomputable`), takes a proof argument, uses a function type, a type
variable, `Subtype`, a type family or a type that is not an inductive type or
holds one that is not (`ℝ` holds a quotient of Cauchy sequences, `Set` is a
predicate), or takes an argument whose type has proof fields.

## Exported exact integer layer

The plane remains Mathlib's `EuclideanSpace ℝ (Fin 2)` (`Point2D`). Three
modules provide exact `Int`-coordinate counterparts that lean-rs compiles to
Rust, related to the real definitions through `IPoint.toPoint2D` and
`toRawPolygon`:

| Module & definitions | Rust shape | Theorems that describe them |
| --- | --- | --- |
| `Exact.lean`: `IPoint`, `ISegment`, `orientI`, `straddlesI`, `crossTestI`, `betweenI`, `onSegI`, `intersectTestI` | structs of `Int`; `-> Int` / `-> bool` | `orient_toPoint2D`, `straddlesI_iff`, `crossTestI_iff`, `betweenI_iff`, `onSegI_iff`, `intersectTestI_iff`, `properlyIntersect_iff_crossTestI`, `intersects_iff_intersectTestI` |
| `ExactPolygon.lean`: `ITriangle`, `ITriangle.isCCW`, `containsTest`, `strictContainsTest`, `crossI`, `signedArea2I`, `edgeContributionI`, `windingNumberI`, `onBoundaryI`, `inRegionI`, `sideCountI`, `edgeCountI`, `checkTriangulationI` | structs / `Vec<IPoint>` / `Vec<(Nat, (Nat, Nat))>`; `-> Int` / `-> Nat` / `-> bool` | `ITriangle.isCCW_iff`, `ITriangle.mem_toSet_iff`, `ITriangle.mem_interior_toSet_iff`, `signedArea2_toRawPolygon`, `windingNumber_toRawPolygon`, `onBoundary_toRawPolygon`, `region_toRawPolygon`, `checkTriangulationI_sound` |
| `ExactEarClip.lean`: `isSimpleI`, `isEarAtI`, `findEarI`, `earClipI` | `(ps: Vec<IPoint>) -> bool` / `-> Option<Vec<(Nat, (Nat, Nat))>>` | `isSimpleI_iff`, `earClipI_sound`, `earClipI_region_and_disjoint`, and in `ExactEarClipComplete.lean` `isEarAtI_iff`, `findEarI_isSome`, `earClipI_complete`, `earClipI_isSome_iff` |

| `ExactCircle.lean`: `dotI`, `sqDistI`, `inCircleI` | `-> Int` | `dot_toPoint2D`, `sqDist_toPoint2D`, `dist_lt_dist_iff_sqDistI`, `dist_le_dist_iff_sqDistI`, `inCircle_toPoint2D`, `inCircleI_pos_iff`, `inCircleI_eq_zero_iff`, `inCircleI_neg_iff` |

| `KdTree.lean`: `IRect`, `KdTree`, `KdTree.rangeQuery`, `KdTree.build` | inductive tree; `-> Vec<IPoint>` | `KdTree.mem_rangeQuery_build` |
| `IntervalTree.lean`: `IvTree`, `IvTree.query`, `IvTree.buildF`, `IvTree.build` | inductive tree; `-> Vec<IPoint>` | `IvTree.mem_query_build` |
| `GreedyStab.lean`: `stabPass`, `swapI`, `sortByRight`, `greedyStab` | `Vec<IPoint> -> Vec<Int>` | `greedyStab_stabs`, `greedyStab_optimal` |
| `Perturbation.lean`: `sosCoeff₁`, `sosCoeff₂`, `orientSoS` | `-> Int` | `orientSoS_ne_zero`, `orientSoS_of_ne_zero`, `orientSoS_spec` |
| `FarthestVoronoi.lean`: `farthestI` | `-> Option<IPoint>` | `farthestI_sound` |
| `ExactDiameter.lean`: `farthestPairI`, `diameterViaHullI` | `-> Option<(IPoint, IPoint)>` | `farthestPairI_sound`, `diam_ptSet_eq`, `diameterViaHullI_sound` |
| `ExactSort.lean`: `lexLe`, `mergeF`, `mergeI`, `msortF`, `msortI`, `dedupAdj`, `sortedPts` | `Vec<IPoint> -> Vec<IPoint>` | `msortI_perm`, `pairwise_msortI`, `mem_sortedPts`, `pairwise_sortedPts` |
| `ExactHull.lean`: `turnsLeftI`, `leftOfAllI`, `checkHullI`, `lexLe`, `popPush`, `halfChainI`, `monotoneChainI`, `convexHullI` | `Vec<IPoint> -> bool` / `-> Vec<IPoint>` / `-> Option<Vec<IPoint>>` | `turnsLeftI_iff`, `leftOfAllI_iff`, `checkHullI_sound`, `checkHullI_sound_polygon`, `convexHullI_sound`, and in `MonotoneChain/Complete.lean` `monotoneChainI_valid`, `convexHullI_eq`, `monotoneChainI_correct` |

| `ExactVoronoi.lean`: `argminI`, `nearestI`, `allPairs`, `closestPairI`, `emptyCircleI`, `checkDelaunayI` | `-> Option<IPoint>` / `-> Option<(IPoint, IPoint)>` / `-> bool` | `argminI_spec`, `nearestI_sound`, `closestPairI_sound`, `emptyCircleI_iff`, `checkDelaunayI_sound`, `checkDelaunayI_voronoi` (`argminI` is generic in the element type and takes a function, so lean-rs needs its specialisations) |

`Search.lean` (`lowerBound`, `rangeCount`) is computable but takes the sequence as a function
`ℕ → ℤ`, which lean-rs does not carry; a Rust wrapper must read an array through it.

### Rational coordinates

`ExactRational.lean` (`QPoint`, `orientQ`, `lineInterQ`, `lineClassQ`, `projLineQ`,
`closestOnSegQ`, `segSqDistQ`, `circumcenterQ`, `inCircleQ`, `affineQ`) is computable and is
evaluated by the kernel in `Examples/Rational.lean`, but lean-rs does **not** export it today:
Lean's `ℚ` is a structure with proof fields (`den_nz`, `reduced`), and lean-rs skips arguments
whose types carry proof fields. What would make it exportable, without changing the theorems: a
wrapper taking numerators and denominators as `Int × Nat` pairs, normalising inside Lean. That is
future work and is not claimed here.

All arithmetic in these modules is arbitrary-precision `Int`; narrowing to
`i64` / `i128` or `usize` in Rust wrappers is ordinary Rust outside the Lean
theorems.

## Why the real-valued layer stays out

Every definition in the real-number core reaches `ℝ` or a type built on it:

| Definitions | What stops lean-rs |
| --- | --- |
| `Point2D.x`, `Point2D.y`, `cross`, `orient`, `Triangle.signedArea2`, `RawPolygon.signedArea2`, `dot`, `sqDist`, `projLine` (`Distance.lean`) | arguments and results in `ℝ`, a quotient of Cauchy sequences, and `Point2D`, which wraps a function into it |
| `Point2D.mk`, `lineInter`, `linMap`, `rotation`, `dualPoint`, `lift`, `liftRing`, `inCircle`, `circumcenter`, `circumsphere`, `Triangle.signedArea`, `RawPolygon.signedArea`, `crossingPoint`, `xL`, `yL`, `Triangle.toPolygon` | `noncomputable` |
| `Straddles`, `CrossTest`, `IntersectTest`, `Triangle.ContainsTest`, `Triangle.StrictContainsTest`, `IsCCW`, `IsCW`, `ConvexVertex`, `ReflexVertex`, `IsEar`, `IsSimple`, `IsTriangulation` | propositions; their decidability over `ℝ` is classical, so they compile to nothing |
| `edgeContribution`, `windingNumber`, `atOrBelow`, `crossRight`, `crossSign`, `crossX`, `winding3` | `noncomputable` (comparisons of reals decided classically) |
| `earClip`, `someEar`, `orientCCW`, `SimplePolygon.earClip` | `noncomputable`: they choose an ear, or an orientation, by `Classical.choice` |
| `RawPolygon`, `ofList`, `next`, `prev`, `edge`, `translate`, `rotate`, `reverse`, `chain`, `shiftLast`, `dropLast`, `removeEar`, `earTriangle`, `idxTriangle` | `RawPolygon.vertex` is a function `Fin n → Point2D`; `Fin P.n` has a bound that is not a literal |
| `SimplePolygon`, `SimplePolygon.reverse`, `SimplePolygon.removeEar` | `Subtype`, with a proof argument for `removeEar` |
| `sideCount`, `edgeCount` | take a `RawPolygon` and indices in `Fin P.n` |
| `mapTri` | type variables and a function argument (it would need `rust_instances`) |
| `farCell`, `voronoiCell`, `halfPlanes`, `ptSet`, `region`, `openRegion`, `OnBoundary`, `toSet`, `offLines`, `leftSector`, `thinLeft` | sets |

None of these is changed to make it exportable. Replacing `ℝ` by `Float` would
make the definitions computable and the theorems false or unprovable, since
floating-point arithmetic is not a field. Instead, the `Int` layer above
computes exact predicates and triangulations and lifts them to `Point2D` by
proof.

## Toolchain note

Upstream lean-rs pins Lean `v4.35.0`, while LeanComputationalGeometry,
LeanGeodesy and LeanGeospatial pin Lean `v4.34.0` and Mathlib `v4.34.0`
together (see `AGENTS.md`). `lean-rust` builds unchanged under Lean `v4.34.0`
(`lake +leanprover/lean4:v4.34.0 build lean-rust`) so it reads the `.olean` IR
produced by this library directly.
