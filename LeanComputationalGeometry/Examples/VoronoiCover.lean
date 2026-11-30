import LeanComputationalGeometry.VoronoiCover

/-!
# Examples: exact covering radii of the unit square

Each value is computed by `decide +kernel` and turned into a two-sided
statement by `coverRadius_eq`.
-/

namespace ComputationalGeometry

/-- The unit square. -/
def unitSquareQ : List QPoint := [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩]

/-- One site at the centre: squared radius `1/2` (the corners). -/
example : coverRadSqQ unitSquareQ [⟨1 / 2, 1 / 2⟩] = 1 / 2 := by decide +kernel

/-- Two sites: squared radius `5/16`. -/
example : coverRadSqQ unitSquareQ [⟨1 / 4, 1 / 2⟩, ⟨3 / 4, 1 / 2⟩] = 5 / 16 := by decide +kernel

/-- Four sites at the centres of the quarters: squared radius `1/8`. -/
def fourSites : List QPoint := [⟨1 / 4, 1 / 4⟩, ⟨3 / 4, 1 / 4⟩, ⟨1 / 4, 3 / 4⟩, ⟨3 / 4, 3 / 4⟩]

example : coverRadSqQ unitSquareQ fourSites = 1 / 8 := by decide +kernel

/-- **The covering radius of the unit square by the four sites is exactly
`√(1/8)`**: every point is within it, and some point is at least that far
from every site. -/
example :
    (∀ p ∈ convexHull ℝ (ptSetQ unitSquareQ), ∃ s ∈ fourSites,
        dist p s.toPoint2D ≤ Real.sqrt (1 / 8)) ∧
      ∃ p ∈ convexHull ℝ (ptSetQ unitSquareQ), ∀ s ∈ fourSites,
        Real.sqrt (1 / 8) ≤ dist p s.toPoint2D := by
  have h := coverRadius_eq unitSquareQ fourSites (by decide) (by decide)
  have hv : ((coverRadSqQ unitSquareQ fourSites : ℚ) : ℝ) = 1 / 8 := by
    rw [show coverRadSqQ unitSquareQ fourSites = 1 / 8 by decide +kernel]; norm_num
  rwa [hv] at h

/-- Sites at three corners: the fourth corner is at distance `1` from the
nearest site; the Voronoi vertex at the centre (squared distance `1/2`) is not
the farthest point. -/
example : coverRadSqQ unitSquareQ [⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩] = 1 := by decide +kernel

/-- Repeated sites change nothing. -/
example : coverRadSqQ unitSquareQ [⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩] = 1 / 2 := by decide +kernel

end ComputationalGeometry
