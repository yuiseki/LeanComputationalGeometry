import LeanComputationalGeometry.MonotoneChain.Simple

/-!
# Convex hulls, worked

`convexHullI` (Andrew's monotone chain, then the certificate check) on:

- a square with an interior point, a point on an edge and a repeated corner;
- a scattered set of eight points;
- degenerate inputs: no points, one point, one point repeated, two points, four collinear points;
- a wrong certificate (a non-convex ring) rejected by `checkHullI`.

Each accepted hull carries `convexHullI_sound`: its convex hull is that of the input.
-/

namespace ComputationalGeometry.Examples.Hull

open ComputationalGeometry

def squarePts : List IPoint :=
  [⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 2⟩]

example : convexHullI squarePts = some [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩] := by decide +kernel

/-- The square's hull, as a statement about Mathlib's convex hull. -/
example : convexHull ℝ (ptSet squarePts) =
    convexHull ℝ (ptSet [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]) :=
  (convexHullI_sound (S := squarePts) (by decide +kernel)).2.1

def scattered : List IPoint :=
  [⟨3, 1⟩, ⟨0, 3⟩, ⟨5, 4⟩, ⟨2, 2⟩, ⟨4, 0⟩, ⟨1, 5⟩, ⟨-1, 1⟩, ⟨3, 3⟩]

/-- `(0, 3)` lies on the hull edge from `(1, 5)` to `(-1, 1)` and is not a vertex. -/
example : convexHullI scattered = some [⟨-1, 1⟩, ⟨4, 0⟩, ⟨5, 4⟩, ⟨1, 5⟩] := by decide +kernel

/-! ## Degenerate inputs -/

example : convexHullI [] = some [] := by decide +kernel
example : convexHullI [⟨3, 4⟩] = some [⟨3, 4⟩] := by decide +kernel
example : convexHullI [⟨3, 4⟩, ⟨3, 4⟩, ⟨3, 4⟩] = some [⟨3, 4⟩] := by decide +kernel
example : convexHullI [⟨3, 4⟩, ⟨1, 1⟩] = some [⟨1, 1⟩, ⟨3, 4⟩] := by decide +kernel
/-- Collinear points: the hull is the segment between the extremes. -/
example : convexHullI [⟨2, 2⟩, ⟨0, 0⟩, ⟨3, 3⟩, ⟨1, 1⟩] = some [⟨0, 0⟩, ⟨3, 3⟩] := by decide +kernel
/-- Vertical collinear points. -/
example : convexHullI [⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩] = some [⟨0, 0⟩, ⟨0, 2⟩] := by decide +kernel

/-! ## Wrong certificates are rejected -/

/-- The L-shaped ring is not convex. -/
example : checkHullI [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩]
    [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩] = false := by decide +kernel
/-- A clockwise hull is rejected. -/
example : checkHullI squarePts [⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨2, 0⟩] = false := by decide +kernel
/-- A hull missing a point is rejected. -/
example : checkHullI squarePts [⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩] = false := by decide +kernel
/-- A pentagram turns left everywhere, but its vertices are not all on the left of its edges. -/
example : checkHullI [⟨2, 0⟩, ⟨4, 4⟩, ⟨0, 2⟩, ⟨4, 2⟩, ⟨0, 4⟩] [⟨0, 2⟩, ⟨4, 2⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨4, 4⟩]
    = false := by decide +kernel

/-- Point location in the certified hull: `(1, 1)` is in the convex hull of the square's points,
`(3, 1)` is not. -/
example : (IPoint.toPoint2D ⟨1, 1⟩) ∈ convexHull ℝ (ptSet squarePts) :=
  (leftOfAllI_iff_mem_convexHull (H := [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]) (by decide +kernel) (by decide +kernel) _).mp
    (by decide +kernel)

example : (IPoint.toPoint2D ⟨3, 1⟩) ∉ convexHull ℝ (ptSet squarePts) := by
  rw [← leftOfAllI_iff_mem_convexHull (H := [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]) (by decide +kernel)
    (by decide +kernel)]
  decide

/-! ## What the certificate does not say

A ring that runs twice around the square turns strictly left at every vertex and has every
point on the left of every edge, so `checkHullI` accepts it, with the right convex hull; but it
is not a simple polygon. Simplicity of the hull ring is a property of the monotone chain's
output, not of every certificate. -/

/-- The square, twice around. -/
def squareTwice : List IPoint :=
  [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]

theorem squareTwice_accepted : checkHullI squarePts squareTwice = true := by decide

theorem squareTwice_locallyConvex : (toRawPolygon squareTwice).LocallyConvex :=
  (turnsLeftI_iff _).mp (by decide)

theorem squareTwice_not_simple : ¬ (toRawPolygon squareTwice).IsSimple := by
  rw [isSimpleI_iff]; decide

/-! ## Completeness: no check needed -/

/-- For any input, the monotone chain's hull is correct; here for the scattered set, without
evaluating anything. -/
example : convexHull ℝ (ptSet (monotoneChainI scattered)) = convexHull ℝ (ptSet scattered) :=
  (monotoneChainI_correct scattered).2

/-- `convexHullI` never fails. -/
example (S : List IPoint) : convexHullI S = some (monotoneChainI S) := convexHullI_eq S

/-- The monotone chain's hull of the scattered set is a simple counterclockwise polygon, from the
general theorems and the vertex count alone. -/
example : (toRawPolygon (monotoneChainI scattered)).IsSimple ∧
    (toRawPolygon (monotoneChainI scattered)).IsCCW :=
  ⟨monotoneChainI_isSimple _ (by decide +kernel), monotoneChainI_isCCW _ (by decide +kernel)⟩

/-- Its winding region is the convex hull of the eight input points. -/
example : (toRawPolygon (monotoneChainI scattered)).region = convexHull ℝ (ptSet scattered) :=
  region_monotoneChainI _ (by decide +kernel)

/-- Collinear input: fewer than three hull vertices, so no polygon. -/
example : ¬ 3 ≤ (monotoneChainI [⟨2, 2⟩, ⟨0, 0⟩, ⟨3, 3⟩, ⟨1, 1⟩]).length := by decide +kernel

/-- For any non-collinear input the hull is a simple counterclockwise polygon bounding the convex
hull. -/
example (S : List IPoint) (h : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, orientI a b c ≠ 0) :
    (toRawPolygon (monotoneChainI S)).IsSimple ∧ (toRawPolygon (monotoneChainI S)).IsCCW ∧
      (toRawPolygon (monotoneChainI S)).region = convexHull ℝ (ptSet S) :=
  have h3 := (three_le_monotoneChainI_iff S).mpr h
  ⟨monotoneChainI_isSimple S h3, monotoneChainI_isCCW S h3, region_monotoneChainI S h3⟩

end ComputationalGeometry.Examples.Hull
