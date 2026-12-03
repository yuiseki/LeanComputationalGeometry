import LeanComputationalGeometry.Extremal.Packing.CircleInCircleReduction
import LeanComputationalGeometry.Extremal.Packing.CircleInCircleAngularBound

/-! # Exact small circle-in-circle optima -/

namespace ComputationalGeometry

private theorem dist_sq_circle_points (r θ φ : ℝ) :
    dist (Point2D.mk (r * Real.cos θ) (r * Real.sin θ))
      (Point2D.mk (r * Real.cos φ) (r * Real.sin φ)) ^ 2 =
      2 * r ^ 2 * (1 - Real.cos (θ - φ)) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [Point2D.mk]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

private noncomputable def pentagonAngle (i : Fin 5) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / 5

private theorem pentagon_cos_le {i j : Fin 5} (hij : i ≠ j) :
    Real.cos (pentagonAngle i - pentagonAngle j) ≤ Real.cos (2 * Real.pi / 5) := by
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcos1 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
    rw [Real.cos_pi_div_five]
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, hcos1]
    nlinarith [hsqrt]
  have hcos4 : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, hcos1]
    ring
  have hcos6 : Real.cos (6 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 6 * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi, hcos1]
    ring
  have hcos8 : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub]
  have hcos2neg : Real.cos (-(2 * Real.pi / 5)) = Real.cos (2 * Real.pi / 5) := by
    rw [Real.cos_neg]
  have hcos4neg : Real.cos (-(4 * Real.pi / 5)) = Real.cos (4 * Real.pi / 5) := by
    rw [Real.cos_neg]
  have hcos6neg : Real.cos (-(6 * Real.pi / 5)) = Real.cos (6 * Real.pi / 5) := by
    rw [Real.cos_neg]
  have hcos8neg : Real.cos (-(8 * Real.pi / 5)) = Real.cos (8 * Real.pi / 5) := by
    rw [Real.cos_neg]
  fin_cases i <;> fin_cases j <;>
    simp only [pentagonAngle] at * <;>
    ring_nf at * <;>
    simp_all <;>
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]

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

/-- The four vertices of a square give the exact four-disk threshold. -/
theorem exists_circleInCirclePacking_four_iff (R : ℝ) :
    (∃ x : Fin 4 → Point2D, IsCircleInCirclePacking R x) ↔
      1 + Real.sqrt 2 ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    have h := circleInCircle_chord_lower_bound (by norm_num) (by norm_num) hx
    have h' : 1 + 1 / Real.sin (Real.pi / 4) ≤ R := by simpa using h
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    rw [hsin] at h'
    have hrecip : 1 / (Real.sqrt 2 / 2) = Real.sqrt 2 := by
      have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      field_simp
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    simpa [hrecip] using h'
  · intro hR
    let x : Fin 4 → Point2D :=
      ![Point2D.mk 1 1, Point2D.mk 1 (-1),
        Point2D.mk (-1) 1, Point2D.mk (-1) (-1)]
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrad (i : Fin 4) : ‖x i‖ ^ 2 = 2 := by
      fin_cases i <;> norm_num [x, Point2D.mk, EuclideanSpace.real_norm_sq_eq]
    have hdist (i j : Fin 4) (hij : i ≠ j) :
        dist (x i) (x j) ^ 2 ≥ 4 := by
      fin_cases i <;> fin_cases j <;>
        norm_num [x, Point2D.mk, dist_eq_norm, EuclideanSpace.real_norm_sq_eq] at *
    refine ⟨x, ?_⟩
    constructor
    · intro i
      have hR' : 0 ≤ R - 1 := by nlinarith [hR, Real.sqrt_nonneg 2]
      have hrad' : ‖x i‖ ≤ R - 1 := by
        apply (sq_le_sq₀ (norm_nonneg _) hR').1
        rw [hrad]
        nlinarith [hR, Real.sqrt_nonneg 2, hsqrt]
      exact hrad'
    · intro i j hij
      apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
      nlinarith [hdist i j hij]

/-- The regular pentagon gives the exact five-disk threshold. -/
theorem exists_circleInCirclePacking_five_iff (R : ℝ) :
    (∃ x : Fin 5 → Point2D, IsCircleInCirclePacking R x) ↔
      1 + 1 / Real.sin (Real.pi / 5) ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    exact circleInCircle_chord_lower_bound (by norm_num) (by norm_num) hx
  · intro hR
    let r : ℝ := 1 / Real.sin (Real.pi / 5)
    let x : Fin 5 → Point2D := fun i =>
      Point2D.mk (r * Real.cos (pentagonAngle i)) (r * Real.sin (pentagonAngle i))
    have hsinpos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hrpos : 0 < r := by dsimp [r]; positivity
    have hside : 2 * r ^ 2 * (1 - Real.cos (2 * Real.pi / 5)) = 4 := by
      have hcos2 := Real.cos_two_mul (Real.pi / 5)
      have hsin2 := Real.sin_sq_add_cos_sq (Real.pi / 5)
      have hangle : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
      rw [hangle, hcos2]
      dsimp [r]
      field_simp
      nlinarith [hsin2]
    have hrad (i : Fin 5) : ‖x i‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [x, Point2D.mk]
      nlinarith [Real.sin_sq_add_cos_sq (pentagonAngle i)]
    have hdist (i j : Fin 5) (hij : i ≠ j) : dist (x i) (x j) ^ 2 ≥ 4 := by
      have heq : dist (x i) (x j) ^ 2 =
          2 * r ^ 2 * (1 - Real.cos (pentagonAngle i - pentagonAngle j)) := by
        simpa [x] using dist_sq_circle_points r (pentagonAngle i) (pentagonAngle j)
      have hcos := pentagon_cos_le hij
      have hfactor : 2 * r ^ 2 * (1 - Real.cos (2 * Real.pi / 5)) ≤
          2 * r ^ 2 * (1 - Real.cos (pentagonAngle i - pentagonAngle j)) := by
        apply mul_le_mul_of_nonneg_left
        · linarith
        · positivity
      rw [hside] at hfactor
      linarith [heq]
    refine ⟨x, ?_⟩
    constructor
    · intro i
      have hR' : 0 ≤ R - 1 := by linarith
      apply (sq_le_sq₀ (norm_nonneg _) hR').1
      rw [hrad]
      nlinarith [hR]
    · intro i j hij
      apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
      nlinarith [hdist i j hij]

/-- A centered regular hexagon gives the exact six-disk threshold. -/
theorem exists_circleInCirclePacking_six_iff (R : ℝ) :
    (∃ x : Fin 6 → Point2D, IsCircleInCirclePacking R x) ↔ 3 ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    exact circleInCircle_three_lower_bound (by norm_num) hx
  · intro hR
    let s : ℝ := Real.sqrt 3
    let x : Fin 6 → Point2D :=
      ![Point2D.mk 2 0, Point2D.mk 1 s, Point2D.mk (-1) s,
        Point2D.mk (-2) 0, Point2D.mk (-1) (-s), Point2D.mk 1 (-s)]
    have hs : s ^ 2 = 3 := by
      dsimp [s]
      exact Real.sq_sqrt (by norm_num)
    have hrad (i : Fin 6) : ‖x i‖ ^ 2 = 4 := by
      fin_cases i <;> norm_num [x, s, Point2D.mk, EuclideanSpace.real_norm_sq_eq, hs]
    have hdist (i j : Fin 6) (hij : i ≠ j) : dist (x i) (x j) ^ 2 ≥ 4 := by
      fin_cases i <;> fin_cases j <;>
        simp_all [x, s, Point2D.mk, dist_eq_norm, EuclideanSpace.real_norm_sq_eq] <;>
        norm_num <;> nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    refine ⟨x, ?_⟩
    constructor
    · intro i
      have hR' : 0 ≤ R - 1 := by linarith
      apply (sq_le_sq₀ (norm_nonneg _) hR').1
      rw [hrad]
      nlinarith [hR]
    · intro i j hij
      apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
      nlinarith [hdist i j hij]

/-- A central disk and a centered regular hexagon give the exact seven-disk
threshold. -/
theorem exists_circleInCirclePacking_seven_iff (R : ℝ) :
    (∃ x : Fin 7 → Point2D, IsCircleInCirclePacking R x) ↔ 3 ≤ R := by
  constructor
  · rintro ⟨x, hx⟩
    let y : Fin 6 → Point2D := fun i => x ⟨i.val, by omega⟩
    have hy : IsCircleInCirclePacking R y := by
      constructor
      · intro i
        exact hx.1 ⟨i.val, by omega⟩
      · intro i j hij
        exact hx.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by
          intro heq
          apply hij
          apply Fin.ext
          exact congrArg (fun k : Fin 7 => k.val) heq)
    exact circleInCircle_three_lower_bound (by norm_num) hy
  · intro hR
    let s : ℝ := Real.sqrt 3
    let x : Fin 7 → Point2D :=
      ![Point2D.mk 0 0, Point2D.mk 2 0, Point2D.mk 1 s,
        Point2D.mk (-1) s, Point2D.mk (-2) 0,
        Point2D.mk (-1) (-s), Point2D.mk 1 (-s)]
    have hs : s ^ 2 = 3 := by
      dsimp [s]
      exact Real.sq_sqrt (by norm_num)
    have hrad (i : Fin 7) : ‖x i‖ ^ 2 = if i = 0 then 0 else 4 := by
      fin_cases i <;> norm_num [x, s, Point2D.mk, EuclideanSpace.real_norm_sq_eq, hs]
    have hdist (i j : Fin 7) (hij : i ≠ j) : dist (x i) (x j) ^ 2 ≥ 4 := by
      fin_cases i <;> fin_cases j <;>
        simp_all [x, s, Point2D.mk, dist_eq_norm, EuclideanSpace.real_norm_sq_eq] <;>
        norm_num <;> nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    refine ⟨x, ?_⟩
    constructor
    · intro i
      fin_cases i
      · change ‖Point2D.mk 0 0‖ ≤ R - 1
        simp only [norm_eq_zero.mpr (by ext <;> norm_num : Point2D.mk 0 0 = 0)]
        linarith
      all_goals
        have hR' : 0 ≤ R - 1 := by linarith
        apply (sq_le_sq₀ (norm_nonneg _) hR').1
        rw [hrad]
        norm_num
        nlinarith [hR]
    · intro i j hij
      apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
      nlinarith [hdist i j hij]

/-- Exact optimal container radii for the first seven cardinalities. The
default value is only a placeholder outside the theorem's stated range.
-/
noncomputable def smallCirclePackingOptimalRadius (n : ℕ) : ℝ :=
  if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 1 + 2 / Real.sqrt 3
  else if n = 4 then 1 + Real.sqrt 2 else if n = 5 then 1 + 1 / Real.sin (Real.pi / 5)
  else if n = 6 then 3 else if n = 7 then 3 else 0

/-- Uniform threshold characterization of circle-in-circle feasibility for
every `n = 1..7`, assembled from the individual exact optimality theorems.
-/
theorem exists_circleInCirclePacking_iff_smallCirclePackingOptimalRadius
    {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (R : ℝ) :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      smallCirclePackingOptimalRadius n ≤ R := by
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn_cases with h | h | h | h | h | h | h
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_one_iff R
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_two_iff R
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_three_iff R
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_four_iff R
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_five_iff R
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_six_iff R
  · subst n
    simpa [smallCirclePackingOptimalRadius] using exists_circleInCirclePacking_seven_iff R

end ComputationalGeometry
