import LeanComputationalGeometry.GridWalk

/-!
# Two segments of one step each way

Both go from cell `(0, 0)` to cell `(1, 1)`, so the bound is `3`. The first meets three cells, the diagonal only two.
-/

namespace ComputationalGeometry.Examples.GridWalk

open ComputationalGeometry.GridWalk Point2D Set

/-- The bound is attained. -/
theorem three_cells : ({(0, 0), (1, 0), (1, 1)} : Set (ℤ × ℤ)) ⊆
    cellsOf (mk (1 / 2) (1 / 4)) (mk (3 / 2) (5 / 4)) := by
  rintro c (rfl | rfl | rfl)
  · exact ⟨0, by norm_num, (cell_along _ _ _).trans (by norm_num)⟩
  · exact ⟨1 / 2, by norm_num, (cell_along _ _ _).trans (by norm_num)⟩
  · exact ⟨1, by norm_num, (cell_along _ _ _).trans (by norm_num)⟩

/-- Through the corner only the cells on the diagonal are met. -/
theorem diagonal : ∀ c ∈ cellsOf (mk (1 / 2) (1 / 2)) (mk (3 / 2) (3 / 2)), c.1 = c.2 := by
  rintro _ ⟨t, -, rfl⟩
  change (cell _).1 = (cell _).2
  rw [cell_along]; simp

end ComputationalGeometry.Examples.GridWalk
