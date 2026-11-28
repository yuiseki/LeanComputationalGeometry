import LeanComputationalGeometry.Clip
import LeanComputationalGeometry.Polygon.Holes
import LeanComputationalGeometry.DCEL

/-!
# Two-dimensional GIS operations, worked

- clipping the square `[0, 2]²` by the half-plane `x ≤ 1`: the generating set keeps `(0, 0)`,
  `(0, 2)`, adds the crossings `(1, 0)`, `(1, 2)`, and also the interior point `(1, 1)` (twice,
  from the diagonals), which is why the output is a generating set and not a vertex ring;
- a square with a square hole: a point in the hole is outside, a point on the hole's boundary is
  inside (OGC closed semantics), a point between the rings is inside; RFC 7946 orientation;
- Boolean combinations: the hole as `outer \ polygon`, and a union;
- a DCEL of a square split along a diagonal (10 half-edges) is valid; breaking one twin link is
  caught.
-/

namespace ComputationalGeometry.Examples.GIS

open ComputationalGeometry

def q (x y : ℚ) : QPoint := ⟨x, y⟩

example : clipQ [q 0 0, q 2 0, q 2 2, q 0 2] (q 1 0) (q 1 1) =
    [q 0 0, q 0 2, q 1 0, q 1 1, q 1 1, q 1 2] := by decide +kernel

def outerSq : List IPoint := [⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 6⟩, ⟨0, 6⟩]
def holeSq : List IPoint := [⟨2, 2⟩, ⟨2, 4⟩, ⟨4, 4⟩, ⟨4, 2⟩]
def donut : IPolygonWithHoles := ⟨outerSq, [holeSq]⟩

example : donut.inRegionHolesI ⟨3, 3⟩ = false := by decide
example : donut.inRegionHolesI ⟨2, 3⟩ = true := by decide
example : donut.inRegionHolesI ⟨1, 1⟩ = true := by decide
example : donut.inRegionHolesI ⟨7, 1⟩ = false := by decide
example : donut.rfc7946Oriented = true := by decide

/-- The same facts about the real region. -/
example : (IPoint.toPoint2D ⟨3, 3⟩) ∉ donut.toPolygon.region := by
  rw [IPolygonWithHoles.mem_region_iff_inRegionHolesI]; decide

/-- A GeoJSON polygon with closed rings. -/
example : IPolygonWithHoles.ofGeoJSON [outerSq ++ [⟨0, 0⟩], holeSq ++ [⟨2, 2⟩]] = some donut := by
  decide

def outerOnly : RegionExpr := .domain [⟨outerSq, []⟩]
def holeOnly : RegionExpr := .domain [⟨holeSq, []⟩]
example : (RegionExpr.diff outerOnly holeOnly).memI ⟨3, 3⟩ = false := by decide
example : (RegionExpr.diff outerOnly holeOnly).memI ⟨1, 3⟩ = true := by decide
example : (RegionExpr.union holeOnly (.compl outerOnly)).memI ⟨7, 7⟩ = true := by decide

/-- A square split along its diagonal. -/
def squareDCEL : DCEL 4 10 where
  origin := ![0, 1, 2, 0, 2, 3, 1, 2, 3, 0]
  twin := ![6, 7, 3, 2, 8, 9, 0, 1, 4, 5]
  next := ![1, 2, 0, 4, 5, 3, 9, 6, 7, 8]
  prev := ![2, 0, 1, 5, 3, 4, 7, 8, 9, 6]

example : squareDCEL.checkDCEL = true := by decide
example : squareDCEL.Valid := (DCEL.checkDCEL_iff _).mp (by decide)
example : { squareDCEL with twin := ![6, 7, 3, 2, 8, 9, 0, 1, 4, 4] }.checkDCEL = false := by decide

def squareIDCEL : IDCEL 4 10 := { squareDCEL with pos := ![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩] }

/-- The outer face turns right, so the check fails on it: the outer face is traversed clockwise. -/
example : squareIDCEL.faceTurnsLeftI = false := by decide

end ComputationalGeometry.Examples.GIS
