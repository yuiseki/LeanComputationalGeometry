import LeanComputationalGeometry.Sectors

/-!
# Example: the upper half-plane at the origin

Its boundary consists of the rays in the directions `0` and `π`. The first departs from the origin, the
second arrives.
-/

namespace ComputationalGeometry.Examples

open Point2D Set Real

/-- The upper half-plane. -/
def upperHalf : Set Point2D := {p | 0 ≤ p.y}

theorem strictMono_two_rays : StrictMono (![0, π] : Fin 2 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pi_pos]

theorem two_rays_turn (i j : Fin 2) : (![0, π] : Fin 2 → ℝ) i < (![0, π] : Fin 2 → ℝ) j + 2 * π := by
  have := pi_pos
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem upperHalf_rays (p : Point2D) (hp : p ∈ frontier upperHalf) (h0 : p ≠ 0) (hd : dist p 0 < 1) :
    ∃ k, p ∈ rayPiece (![0, π] : Fin 2 → ℝ) 0 1 k := by
  have hy : 0 = p.y := frontier_le_subset_eq continuous_const (by fun_prop) hp
  have hx : p.x ≠ 0 := fun h => h0 (Point2D.ext h hy.symm)
  rw [dist_zero_eq, ← hy, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs] at hd
  rcases hx.lt_or_gt with h | h
  · exact ⟨1, -p.x, ⟨by linarith, by linarith [neg_le_abs p.x]⟩,
      Point2D.ext (by simp [polar]) (by simp [polar, ← hy])⟩
  · exact ⟨0, p.x, ⟨h, by linarith [le_abs_self p.x]⟩,
      Point2D.ext (by simp [polar]) (by simp [polar, ← hy])⟩

/-- Each of the two sectors is inside or outside. -/
theorem upperHalf_sector (j : Fin 2) :
    sector (![0, π] : Fin 2 → ℝ) 0 1 j ⊆ upperHalf ∨
      Disjoint (sector (![0, π] : Fin 2 → ℝ) 0 1 j) upperHalf :=
  sector_subset_or_disjoint strictMono_two_rays two_rays_turn upperHalf_rays j

end ComputationalGeometry.Examples
