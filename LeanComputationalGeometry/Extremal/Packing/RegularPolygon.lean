import LeanComputationalGeometry.Point

/-! # Regular polygon point configurations -/

namespace ComputationalGeometry

/-- The cosine decreases as the shorter circular separation grows from one
step to a half turn. -/
private theorem cos_regular_step_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hsmall : 2 * d ≤ n) :
    Real.cos (2 * Real.pi * (d : ℝ) / (n : ℝ)) ≤
      Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by positivity
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hsmallR : 2 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
  have hlowNum : 2 * Real.pi ≤ (2 * Real.pi) * (d : ℝ) := by
    nlinarith [Real.pi_pos, hdR]
  have hlow : 2 * Real.pi / (n : ℝ) ≤
      (2 * Real.pi) * (d : ℝ) / (n : ℝ) := by
    exact (div_le_div_iff₀ hnR hnR).2 (by nlinarith [hlowNum, hnR])
  have huppNum : (2 * Real.pi) * (d : ℝ) ≤ Real.pi * (n : ℝ) := by
    nlinarith [Real.pi_pos, hsmallR]
  have hupp : (2 * Real.pi) * (d : ℝ) / (n : ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hnR).2
    nlinarith [huppNum]
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity) hupp hlow

/-- Every nonzero cyclic step among `n` vertices has cosine at most the cosine
of one step. -/
private theorem cos_regular_gap_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hdn : d < n) :
    Real.cos (2 * Real.pi * (d : ℝ) / (n : ℝ)) ≤
      Real.cos (2 * Real.pi / (n : ℝ)) := by
  by_cases hsmall : 2 * d ≤ n
  · exact cos_regular_step_le hn hd hsmall
  · have hlarge : n < 2 * d := Nat.lt_of_not_ge hsmall
    let e := n - d
    have he : 1 ≤ e := by dsimp [e]; omega
    have hesmall : 2 * e ≤ n := by dsimp [e]; omega
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hangle : 2 * Real.pi * (d : ℝ) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (e : ℝ) / (n : ℝ) := by
      dsimp [e]
      rw [Nat.cast_sub (Nat.le_of_lt hdn)]
      field_simp [hnR]
      ring
    rw [hangle, Real.cos_two_pi_sub]
    exact cos_regular_step_le hn he hesmall

/-- The polar angle assigned to a vertex of a regular `n`-gon. -/
noncomputable def regularPolygonAngle (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (n : ℝ)

/-- A vertex of a radius-`ρ` regular polygon in the computational plane. -/
noncomputable def regularPolygonPoint {n : ℕ} (ρ : ℝ) (i : Fin n) : Point2D :=
  Point2D.mk (ρ * Real.cos (regularPolygonAngle n i))
    (ρ * Real.sin (regularPolygonAngle n i))

/-- The norm of a regular polygon vertex is its prescribed radius. -/
theorem norm_regularPolygonPoint {n : ℕ} (ρ : ℝ) (i : Fin n) :
    ‖regularPolygonPoint ρ i‖ ^ 2 = ρ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [regularPolygonPoint, Point2D.mk]
  nlinarith [Real.sin_sq_add_cos_sq (regularPolygonAngle n i)]

/-- Squared distance between two polar points on a common circle. -/
theorem dist_sq_regularPolygonPoint {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j) ^ 2 =
      2 * ρ ^ 2 * (1 - Real.cos
        (regularPolygonAngle n i - regularPolygonAngle n j)) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [regularPolygonPoint, Point2D.mk]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq (regularPolygonAngle n i),
    Real.sin_sq_add_cos_sq (regularPolygonAngle n j)]

private theorem cos_regularPolygon_pair_le {n : ℕ} (hn : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    Real.cos (regularPolygonAngle n i - regularPolygonAngle n j) ≤
      Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by positivity
  have hval : i.val ≠ j.val := fun he => hij (Fin.ext he)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · let d := j.val - i.val
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdn : d < n := by dsimp [d]; omega
    have hdiff : regularPolygonAngle n i - regularPolygonAngle n j =
        -(2 * Real.pi * (d : ℝ) / (n : ℝ)) := by
      dsimp [regularPolygonAngle, d]
      rw [Nat.cast_sub (Nat.le_of_lt hlt)]
      field_simp [hnR.ne']
      ring
    rw [hdiff, Real.cos_neg]
    exact cos_regular_gap_le hn hd hdn
  · let d := i.val - j.val
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdn : d < n := by dsimp [d]; omega
    have hdiff : regularPolygonAngle n i - regularPolygonAngle n j =
        2 * Real.pi * (d : ℝ) / (n : ℝ) := by
      dsimp [regularPolygonAngle, d]
      rw [Nat.cast_sub (Nat.le_of_lt hgt)]
      field_simp [hnR.ne']
    rw [hdiff]
    exact cos_regular_gap_le hn hd hdn

private theorem regularPolygon_side_sq (n : ℕ) (ρ : ℝ) :
    2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) =
      (2 * ρ * Real.sin (Real.pi / (n : ℝ))) ^ 2 := by
  have hcos := Real.cos_two_mul (Real.pi / (n : ℝ))
  have htrig : 1 - Real.cos (2 * (Real.pi / (n : ℝ))) =
      2 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 := by
    rw [hcos]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))]
  have hangle : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
  rw [hangle, htrig]
  ring

private theorem regularPolygon_sin_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.sin (Real.pi / (n : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by positivity
  have hnR2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hnR
  have hpi_lt : Real.pi / (n : ℝ) < Real.pi := by
    apply (div_lt_iff₀ hnR).2
    nlinarith [Real.pi_pos, hnR2]
  exact Real.sin_pos_of_pos_of_lt_pi hpi hpi_lt

/-- The least distance between distinct vertices of the radius-`ρ` regular
polygon is at least its side length `2ρ sin (π/n)`. -/
theorem dist_regularPolygonPoint_lower {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (i j : Fin n) (hij : i ≠ j) :
    2 * ρ * Real.sin (Real.pi / (n : ℝ)) ≤
      dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j) := by
  have hsin : 0 < Real.sin (Real.pi / (n : ℝ)) := regularPolygon_sin_pos hn
  have hside := regularPolygon_side_sq n ρ
  have hcos := cos_regularPolygon_pair_le hn hij
  have hfactor : 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) ≤
      2 * ρ ^ 2 * (1 - Real.cos
        (regularPolygonAngle n i - regularPolygonAngle n j)) := by
    apply mul_le_mul_of_nonneg_left
    · linarith
    · positivity
  have hdist := dist_sq_regularPolygonPoint ρ i j
  rw [hside] at hfactor
  apply (sq_le_sq₀ (by positivity) dist_nonneg).1
  rw [hdist]
  exact hfactor

/-- Consecutive vertices attain the regular polygon side length. -/
theorem dist_regularPolygonPoint_adjacent {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    dist (regularPolygonPoint ρ (⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩ : Fin n))
      (regularPolygonPoint ρ (⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn⟩ : Fin n)) =
        2 * ρ * Real.sin (Real.pi / (n : ℝ)) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide : 1 < 2) hn
  let i : Fin n := ⟨0, hn0⟩
  let j : Fin n := ⟨1, hn1⟩
  have hangle0 : regularPolygonAngle n i = 0 := by simp [regularPolygonAngle, i]
  have hangle1 : regularPolygonAngle n j = 2 * Real.pi / (n : ℝ) := by
    simp [regularPolygonAngle, j]
  have hsin : 0 < Real.sin (Real.pi / (n : ℝ)) := regularPolygon_sin_pos hn
  have hsq : dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j) ^ 2 =
      (2 * ρ * Real.sin (Real.pi / (n : ℝ))) ^ 2 := by
    rw [dist_sq_regularPolygonPoint, hangle0, hangle1, zero_sub, Real.cos_neg,
      regularPolygon_side_sq n ρ]
  have hsq' : (2 * ρ * Real.sin (Real.pi / (n : ℝ))) ^ 2 =
      dist (regularPolygonPoint ρ ⟨0, hn0⟩) (regularPolygonPoint ρ ⟨1, hn1⟩) ^ 2 := by
    simpa [i, j] using hsq.symm
  exact ((sq_eq_sq₀ (by positivity) dist_nonneg).1 hsq').symm

/-- The minimum pairwise distance among the regular polygon vertices is exactly
the side length, attained at consecutive vertices. -/
theorem regularPolygon_minimum_distance {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (∀ i j : Fin n, i ≠ j →
      2 * ρ * Real.sin (Real.pi / (n : ℝ)) ≤
        dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j)) ∧
    ∃ i j : Fin n, i ≠ j ∧
      dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j) =
        2 * ρ * Real.sin (Real.pi / (n : ℝ)) := by
  refine ⟨fun i j hij => dist_regularPolygonPoint_lower hn hρ i j hij, ?_⟩
  let i : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let j : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  refine ⟨i, j, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    norm_num at this
  · simpa [i, j] using dist_regularPolygonPoint_adjacent hn hρ

/-- Rotation and reflection by a linear isometry preserve the regular polygon's
minimum pairwise distance and its adjacent-vertex equality case. -/
theorem regularPolygon_minimum_distance_isometry {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (f : Point2D ≃ₗᵢ[ℝ] Point2D) :
    (∀ i j : Fin n, i ≠ j →
      2 * ρ * Real.sin (Real.pi / (n : ℝ)) ≤
        dist (f (regularPolygonPoint ρ i)) (f (regularPolygonPoint ρ j))) ∧
    ∃ i j : Fin n, i ≠ j ∧
      dist (f (regularPolygonPoint ρ i)) (f (regularPolygonPoint ρ j)) =
        2 * ρ * Real.sin (Real.pi / (n : ℝ)) := by
  obtain ⟨hlower, ⟨i, j, hij, hadj⟩⟩ := regularPolygon_minimum_distance hn hρ
  refine ⟨?_, ⟨i, j, hij, ?_⟩⟩
  · intro i j hij
    rw [f.isometry.dist_eq]
    exact hlower i j hij
  · rw [f.isometry.dist_eq]
    exact hadj

end ComputationalGeometry
