import LeanComputationalGeometry.Extremal.Packing.CircleInCircleReduction

/-! # Exact small circle-in-circle optima -/

namespace ComputationalGeometry

/-- One unit disk fits in a disk of radius `R` exactly when `R ≥ 1`. -/
theorem exists_circleInCirclePacking_one_iff (R : ℝ) :
    (∃ x : Fin 1 → Point2D, IsCircleInCirclePacking R x) ↔ 1 ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    have h0 := hx.1 0
    have hnorm : 0 ≤ ‖x 0‖ := norm_nonneg _
    linarith
  · intro hR
    refine ⟨![Point2D.mk 0 0], ?_⟩
    constructor
    · intro i
      fin_cases i
      change ‖Point2D.mk 0 0‖ ≤ R - 1
      have hnorm : ‖Point2D.mk 0 0‖ = 0 := by
        rw [norm_eq_zero]
        simp [Point2D.mk]
      rw [hnorm]
      linarith
    · intro i j hij
      fin_cases i
      fin_cases j
      exact (hij rfl).elim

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

/-- The three vertices of a centered equilateral triangle give the exact
three-disk threshold. -/
theorem exists_circleInCirclePacking_three_iff (R : ℝ) :
    (∃ x : Fin 3 → Point2D, IsCircleInCirclePacking R x) ↔
      1 + 2 / Real.sqrt 3 ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    have hmoment := moment_lower_bound_of_circleInCirclePacking (by norm_num : 2 ≤ 3) hx
    have hsqrt : Real.sqrt (2 * ((3 : ℝ) - 1) / 3) = 2 / Real.sqrt 3 := by
      have hroot : Real.sqrt (4 / 3) = 2 / Real.sqrt 3 := by
        apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
        rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
        norm_num
      rw [show 2 * ((3 : ℝ) - 1) / 3 = 4 / 3 by norm_num, hroot]
    simpa [hsqrt] using hmoment
  · intro hR
    let s : ℝ := 1 / Real.sqrt 3
    let x : Fin 3 → Point2D :=
      ![Point2D.mk (2 * s) 0, Point2D.mk (-s) 1, Point2D.mk (-s) (-1)]
    have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hs : s ^ 2 = 1 / 3 := by
      dsimp [s]
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
      norm_num
    have hs_nonneg : 0 ≤ s := by dsimp [s]; positivity
    have hbound (i : Fin 3) : ‖x i‖ ^ 2 = (2 * s) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      fin_cases i <;> norm_num [x, Point2D.mk, hs] <;> ring_nf <;> nlinarith [hs]
    have hdist (i j : Fin 3) (hij : i ≠ j) : dist (x i) (x j) ^ 2 = 4 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      fin_cases i
      · fin_cases j
        · exact (hij rfl).elim
        · norm_num [x, Point2D.mk, hs]; nlinarith [hs]
        · norm_num [x, Point2D.mk, hs]; nlinarith [hs]
      · fin_cases j
        · norm_num [x, Point2D.mk, hs]; nlinarith [hs]
        · exact (hij rfl).elim
        · norm_num [x, Point2D.mk]
      · fin_cases j
        · norm_num [x, Point2D.mk, hs]; nlinarith [hs]
        · norm_num [x, Point2D.mk]
        · exact (hij rfl).elim
    refine ⟨x, ?_⟩
    constructor
    · intro i
      have hR' : 0 ≤ R - 1 := by
        have hpos : 0 ≤ 2 / Real.sqrt 3 := by positivity
        linarith [hR]
      have hrad : 2 * s ≤ R - 1 := by
        have hrad' : 2 / Real.sqrt 3 ≤ R - 1 := by linarith [hR]
        have heq : 2 * s = 2 / Real.sqrt 3 := by dsimp [s]; ring
        rw [heq]
        exact hrad'
      apply (sq_le_sq₀ (norm_nonneg _) hR').1
      rw [hbound i]
      nlinarith [hrad]
    · intro i j hij
      have hdist' := hdist i j hij
      apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
      rw [hdist']
      norm_num

end ComputationalGeometry
