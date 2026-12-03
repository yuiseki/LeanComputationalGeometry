import LeanComputationalGeometry.Point
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Second moments of finite point configurations -/

namespace ComputationalGeometry

/-- The ordered-pair second moment identity in a real inner product space. -/
theorem sum_ordered_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) :
    (∑ i, ∑ j, ‖x i - x j‖ ^ 2) =
      2 * ((n : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖∑ i, x i‖ ^ 2) := by
  classical
  simp_rw [norm_sub_sq_real]
  have hinner : (∑ i, ∑ j, inner ℝ (x i) (x j)) = ‖∑ i, x i‖ ^ 2 := by
    calc
      (∑ i, ∑ j, inner ℝ (x i) (x j)) =
          ∑ i, inner ℝ (x i) (∑ j, x j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (inner_sum Finset.univ x (x i)).symm
      _ = inner ℝ (∑ i, x i) (∑ i, x i) := (sum_inner Finset.univ x _).symm
      _ = ‖∑ i, x i‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfirst : (∑ i : Fin n, ∑ j : Fin n, ‖x i‖ ^ 2) =
      (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ‖x i‖ ^ 2) =
          ∑ i : Fin n, (n : ℝ) * ‖x i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) := by rw [Finset.mul_sum]
  have hthird : (∑ i : Fin n, ∑ j : Fin n, ‖x j‖ ^ 2) =
      (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) := by
    rw [Finset.sum_comm, hfirst]
  have hmiddle : (∑ i : Fin n, ∑ j : Fin n, 2 * inner ℝ (x i) (x j)) =
      2 * ‖∑ i, x i‖ ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, 2 * inner ℝ (x i) (x j)) =
          ∑ i, 2 * (∑ j, inner ℝ (x i) (x j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum]
      _ = 2 * (∑ i : Fin n, ∑ j : Fin n, inner ℝ (x i) (x j)) := by
        rw [← Finset.mul_sum]
      _ = 2 * ‖∑ i, x i‖ ^ 2 := by rw [hinner]
  rw [hfirst, hthird, hmiddle]
  ring

end ComputationalGeometry
