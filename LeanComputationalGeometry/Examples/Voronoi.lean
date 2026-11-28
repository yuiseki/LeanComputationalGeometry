import LeanComputationalGeometry.FarthestVoronoi

/-!
# Nearest neighbours, closest pairs and Delaunay certificates, worked

- the nearest of five sites to a query point, and the query in that site's Voronoi cell;
- the closest pair of six points, and a duplicated point at distance `0`;
- the unit square split along a diagonal: cocircular, so both diagonals give empty-circle
  (Delaunay) triangulations — Delaunay triangulations are not unique;
- a thin quadrilateral where only one diagonal passes, the other rejected;
- a triangle with a site strictly inside its circumcircle rejected.
-/

namespace ComputationalGeometry.Examples.Voronoi

open ComputationalGeometry

def sites : List IPoint := [⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨4, 4⟩, ⟨2, 1⟩]

example : nearestI ⟨3, 1⟩ sites = some ⟨2, 1⟩ := by decide

/-- `(3, 1)` lies in the Voronoi cell of `(2, 1)`. -/
example : (IPoint.toPoint2D ⟨3, 1⟩) ∈ voronoiCell (ptSet sites) (IPoint.toPoint2D ⟨2, 1⟩) :=
  (nearestI_sound (q := ⟨3, 1⟩) (S := sites) (by decide)).2.2

/-- Ties go to the first site. -/
example : nearestI ⟨2, 2⟩ [⟨0, 0⟩, ⟨4, 4⟩] = some ⟨0, 0⟩ := by decide
example : nearestI ⟨2, 2⟩ [] = none := by decide

def cloud : List IPoint := [⟨0, 0⟩, ⟨5, 5⟩, ⟨9, 1⟩, ⟨6, 6⟩, ⟨2, 8⟩, ⟨-3, 4⟩]

example : closestPairI cloud = some (⟨5, 5⟩, ⟨6, 6⟩) := by decide

example : ∀ c d, List.Sublist [c, d] cloud →
    dist (IPoint.toPoint2D ⟨5, 5⟩) (IPoint.toPoint2D ⟨6, 6⟩) ≤ dist c.toPoint2D d.toPoint2D :=
  (closestPairI_sound (S := cloud) (by decide)).2

/-- A repeated point is a pair at distance `0`. -/
example : closestPairI [⟨1, 1⟩, ⟨7, 3⟩, ⟨1, 1⟩] = some (⟨1, 1⟩, ⟨1, 1⟩) := by decide
example : closestPairI [⟨1, 1⟩] = none := by decide

/-! ## Delaunay certificates -/

def square : List IPoint := [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩]

/-- Both diagonals of the square give empty-circle triangulations: the four points are
cocircular, so the Delaunay triangulation is not unique. -/
example : checkDelaunayI square [(0, 1, 2), (0, 2, 3)] = true := by decide
example : checkDelaunayI square [(0, 1, 3), (1, 2, 3)] = true := by decide

def kite : List IPoint := [⟨0, 0⟩, ⟨4, -1⟩, ⟨8, 0⟩, ⟨4, 1⟩]

/-- In the flat kite, the short diagonal passes and the long one fails. -/
example : checkDelaunayI kite [(0, 1, 3), (1, 2, 3)] = true := by decide
example : checkDelaunayI kite [(0, 1, 2), (0, 2, 3)] = false := by decide

/-- The certificate proves the empty-circle property and the duality. -/
example : ∃ a b c, kite[0]? = some a ∧ kite[1]? = some b ∧ kite[3]? = some c ∧
    0 < orientI a b c ∧ EmptyCircle (ptSet kite) a.toPoint2D b.toPoint2D c.toPoint2D :=
  checkDelaunayI_sound (ts := [(0, 1, 3), (1, 2, 3)]) (by decide) (0, 1, 3) (by simp)

/-- A clockwise triple and an out-of-range index are rejected. -/
example : checkDelaunayI square [(0, 2, 1)] = false := by decide
example : checkDelaunayI square [(0, 1, 7)] = false := by decide

/-- The local check is only local: the empty list passes for the square, a set of four
non-collinear sites. -/
example : checkDelaunayI square [] = true := checkDelaunayI_nil _
/-- So does half a triangulation. -/
example : checkDelaunayI square [(0, 1, 2)] = true := by decide

end ComputationalGeometry.Examples.Voronoi

namespace ComputationalGeometry.Examples.FarthestVoronoi

open ComputationalGeometry

/-- The farthest of five sites from `(1, 1)` is `(4, 4)`, and `(1, 1)` is in its farthest cell. -/
example : farthestI ⟨1, 1⟩ ComputationalGeometry.Examples.Voronoi.sites = some ⟨4, 4⟩ := by decide

example : (IPoint.toPoint2D ⟨1, 1⟩) ∈
    farCell (ptSet ComputationalGeometry.Examples.Voronoi.sites) (IPoint.toPoint2D ⟨4, 4⟩) :=
  (farthestI_sound (q := ⟨1, 1⟩) (by decide)).2

end ComputationalGeometry.Examples.FarthestVoronoi
