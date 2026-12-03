import LeanComputationalGeometry.Extremal.Packing.CircleInCircleReduction

/-! # Exact small circle-in-circle optima -/

namespace ComputationalGeometry

/-- Two unit disks fit in a disk of radius `R` exactly when `R ≥ 2`. -/
theorem exists_circleInCirclePacking_two_iff (R : ℝ) :
    (∃ x : Fin 2 → Point2D, IsCircleInCirclePacking R x) ↔ 2 ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    have hdist := hx.2 0 1 (by decide)
    have htriangle : dist (x 0) (x 1) ≤ ‖x 0‖ + ‖x 1‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le _ _
    have h0 := hx.1 0
    have h1 := hx.1 1
    linarith
  · intro hR
    let x : Fin 2 → Point2D := ![Point2D.mk (-1) 0, Point2D.mk 1 0]
    refine ⟨x, ?_⟩
    constructor
    · intro i
      fin_cases i
      · change ‖Point2D.mk (-1) 0‖ ≤ R - 1
        have hs : ‖Point2D.mk (-1) 0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          norm_num [Point2D.mk]
        have hn : 0 ≤ ‖Point2D.mk (-1) 0‖ := norm_nonneg _
        nlinarith
      · change ‖Point2D.mk 1 0‖ ≤ R - 1
        have hs : ‖Point2D.mk 1 0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          norm_num [Point2D.mk]
        have hn : 0 ≤ ‖Point2D.mk 1 0‖ := norm_nonneg _
        nlinarith
    · intro i j hij
      fin_cases i <;> fin_cases j
      · contradiction
      · change 2 ≤ dist (Point2D.mk (-1) 0) (Point2D.mk 1 0)
        apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        norm_num [Point2D.mk]
      · change 2 ≤ dist (Point2D.mk 1 0) (Point2D.mk (-1) 0)
        apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        norm_num [Point2D.mk]
      · contradiction

end ComputationalGeometry
