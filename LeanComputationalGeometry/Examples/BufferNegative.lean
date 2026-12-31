import LeanComputationalGeometry.BufferNegative

/-!
# Example: growing does not undo shrinking

The square `[0, 2] × [0, 2]`, shrunk by `1` and grown by `1`, loses its corners.
-/

namespace ComputationalGeometry.Examples

open Point2D Set

/-- The square `[0, 2] × [0, 2]` as a set. -/
def fullSquare : Set Point2D := {p | (0 ≤ p.x ∧ p.x ≤ 2) ∧ 0 ≤ p.y ∧ p.y ≤ 2}

/-- The corner is lost. -/
theorem corner_lost : mk 0 0 ∈ fullSquare ∧ mk 0 0 ∉ buffer 1 (erode 1 fullSquare) := by
  refine ⟨by norm_num [fullSquare], ?_⟩
  rintro ⟨q, hq, hd⟩
  have h1 : (q + mk (-1) 0) ∈ fullSquare := hq _ (by
    rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_eq_sqDist]; simp [sqDist])
  have h2 : (q + mk 0 (-1)) ∈ fullSquare := hq _ (by
    rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_eq_sqDist]; simp [sqDist])
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_eq_sqDist] at hd
  simp only [fullSquare, mem_ofPred_eq, x_add, y_add, x_mk, y_mk] at h1 h2
  simp only [sqDist, x_mk, y_mk] at hd
  nlinarith [h1.1.1, h2.2.1]

end ComputationalGeometry.Examples
