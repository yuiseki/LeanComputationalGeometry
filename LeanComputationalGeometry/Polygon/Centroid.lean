import LeanComputationalGeometry.Polygon.WindingArea

/-!
# The centre of mass of a polygon

The formula with `(x_i + x_{i+1}) (x_i y_{i+1} - x_{i+1} y_i)`, summed over the edges and divided by three
times the shoelace sum, is the centre of mass of the region a ring winds around.

* `momentX_eq_integral`, `momentY_eq_integral`: the two sums are six times the integrals of `x` and of `y`
  over the plane, each point counted with its winding number. For a simple counterclockwise polygon that
  number is one inside and zero outside (`IsSimple.windingNumber_cases`), and for a clockwise one minus
  one, so the integrals are those over the region.
* `centreOfMass_x_mul`, `centreOfMass_y_mul`: **the centre of mass times the area is the integral.**
* `centreOfMass_translate`: programs first move the polygon close to the origin, which changes nothing.
* `centreOfMass_triangle`: for a triangle it is the mean of the vertices. For other polygons it is not:
  see `Examples/Centroid.lean`.

The integrals are iterated one-dimensional integrals over a square that contains the ring, as in
`Polygon/WindingArea.lean`.
-/

namespace ComputationalGeometry

open Set Point2D MeasureTheory

/-! ## Along a horizontal line -/

theorem integral_id_step {X₀ X₁ c : ℝ} (h₀ : X₀ ≤ c) (h₁ : c ≤ X₁) :
    ∫ x in X₀..X₁, x * (if x < c then (1 : ℝ) else 0) = (c ^ 2 - X₀ ^ 2) / 2 := by
  classical
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc X₀ X₁ →
      x * (if x < c then (1 : ℝ) else 0) = {x | x ≤ c}.indicator (fun x => x) x := by
    filter_upwards [Measure.ae_ne volume c] with x hx _
    by_cases hlt : x < c
    · simp [hlt, hlt.le]
    · have : ¬ x ≤ c := fun h => hlt (lt_of_le_of_ne h hx)
      simp [hlt, this]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_indicator ⟨h₀, h₁⟩,
    integral_id]

theorem integral_id_mul_edgeContribution_mk (a b : Point2D) (y : ℝ) {X₀ X₁ : ℝ}
    (h₀ : X₀ ≤ min a.x b.x) (h₁ : max a.x b.x ≤ X₁) :
    ∫ x in X₀..X₁, x * (edgeContribution (mk x y) a b : ℝ) =
      crossSign a b y * ((crossX a b y ^ 2 - X₀ ^ 2) / 2) := by
  classical
  simp_rw [edgeContribution_mk, mul_left_comm _ (crossSign a b y)]
  rw [intervalIntegral.integral_const_mul]
  by_cases hs : crossSign a b y = 0
  · simp [hs]
  · obtain ⟨hc₀, hc₁⟩ := crossX_mem hs
    rw [integral_id_step (h₀.trans hc₀) (hc₁.trans h₁)]

/-! ## Across the heights -/

theorem crossSign_mul_indicator (a b : Point2D) (g : ℝ → ℝ) (y : ℝ) :
    crossSign a b y * g y = (Ico a.y b.y).indicator g y - (Ico b.y a.y).indicator g y := by
  classical
  by_cases hu : a.y ≤ y ∧ y < b.y
  · have : ¬ (b.y ≤ y ∧ y < a.y) := fun h => by linarith [h.1, h.2, hu.1, hu.2]
    simp [crossSign, hu, indicator, mem_Ico, this]
  · by_cases hd : b.y ≤ y ∧ y < a.y
    · simp [crossSign, hu, hd, indicator, mem_Ico]
    · simp [crossSign, hu, hd, indicator, mem_Ico]

theorem intervalIntegrable_indicator_Ico {g : ℝ → ℝ} (hg : Continuous g) (α β Y₀ Y₁ : ℝ) :
    IntervalIntegrable ((Ico α β).indicator g) volume Y₀ Y₁ :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hg.intervalIntegrable Y₀ Y₁)).indicator
    measurableSet_Ico)

theorem intervalIntegrable_crossSign_mul (a b : Point2D) {g : ℝ → ℝ} (hg : Continuous g) (Y₀ Y₁ : ℝ) :
    IntervalIntegrable (fun y => crossSign a b y * g y) volume Y₀ Y₁ := by
  simp_rw [crossSign_mul_indicator]
  exact (intervalIntegrable_indicator_Ico hg _ _ _ _).sub (intervalIntegrable_indicator_Ico hg _ _ _ _)

/-- Integrated over all heights with the crossing sign, a function is integrated along the edge. -/
theorem integral_crossSign_mul (a b : Point2D) {g : ℝ → ℝ} (hg : Continuous g) {Y₀ Y₁ : ℝ}
    (h₀ : Y₀ < min a.y b.y) (h₁ : max a.y b.y ≤ Y₁) :
    ∫ y in Y₀..Y₁, crossSign a b y * g y = ∫ y in a.y..b.y, g y := by
  simp_rw [crossSign_mul_indicator]
  rw [intervalIntegral.integral_sub (intervalIntegrable_indicator_Ico hg _ _ _ _)
    (intervalIntegrable_indicator_Ico hg _ _ _ _)]
  rcases le_total a.y b.y with hab | hab
  · rw [integral_indicator_Ico (lt_of_lt_of_le h₀ (min_le_left _ _)) hab ((le_max_right _ _).trans h₁)]
    simp [Ico_eq_empty (not_lt.mpr hab)]
  · rw [integral_indicator_Ico (lt_of_lt_of_le h₀ (min_le_right _ _)) hab ((le_max_left _ _).trans h₁)]
    simp only [Ico_eq_empty (not_lt.mpr hab), indicator_empty, intervalIntegral.integral_zero, zero_sub]
    rw [← intervalIntegral.integral_symm]

theorem integral_crossX_sq (a b : Point2D) (X₀ : ℝ) :
    ∫ y in a.y..b.y, (crossX a b y ^ 2 - X₀ ^ 2) / 2 =
      (b.y - a.y) * ((a.x ^ 2 + a.x * b.x + b.x ^ 2) / 3 - X₀ ^ 2) / 2 := by
  by_cases hab : a.y = b.y
  · simp [hab]
  have hd : b.y - a.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  set k := (b.x - a.x) / (b.y - a.y) with hk
  have hc : ∀ y, crossX a b y = a.x + k * (y - a.y) := fun y => by rw [crossX, hk]; ring
  have hkd : k * (b.y - a.y) = b.x - a.x := by rw [hk]; field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a.y) (b := b.y)
    (f := fun y => (a.x ^ 2 * (y - a.y) + a.x * k * (y - a.y) ^ 2 + k ^ 2 * (y - a.y) ^ 3 / 3 -
      X₀ ^ 2 * (y - a.y)) / 2) (f' := fun y => (crossX a b y ^ 2 - X₀ ^ 2) / 2) (fun y _ => by
        have h1 := (hasDerivAt_id' y).sub_const a.y
        convert ((((h1.const_mul (a.x ^ 2)).add ((h1.pow 2).const_mul (a.x * k))).add
          (((h1.pow 3).const_mul (k ^ 2)).div_const 3)).sub (h1.const_mul (X₀ ^ 2))).div_const 2 using 1
        rw [hc]; push_cast; ring) (Continuous.intervalIntegrable (by simp only [hc]; fun_prop) _ _)
  rw [h]
  have hbx : b.x = a.x + k * (b.y - a.y) := by rw [hkd]; ring
  rw [hbx]; ring

theorem integral_mul_crossX (a b : Point2D) (X₀ : ℝ) :
    ∫ y in a.y..b.y, y * (crossX a b y - X₀) =
      (b.y - a.y) * ((2 * a.x * a.y + a.x * b.y + b.x * a.y + 2 * b.x * b.y) / 6 -
        X₀ * (a.y + b.y) / 2) := by
  by_cases hab : a.y = b.y
  · simp [hab]
  have hd : b.y - a.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  set k := (b.x - a.x) / (b.y - a.y) with hk
  have hc : ∀ y, crossX a b y = a.x + k * (y - a.y) := fun y => by rw [crossX, hk]; ring
  have hkd : k * (b.y - a.y) = b.x - a.x := by rw [hk]; field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a.y) (b := b.y)
    (f := fun y => (a.x - X₀) * a.y * (y - a.y) + (a.x - X₀ + k * a.y) * (y - a.y) ^ 2 / 2 +
      k * (y - a.y) ^ 3 / 3) (f' := fun y => y * (crossX a b y - X₀)) (fun y _ => by
        have h1 := (hasDerivAt_id' y).sub_const a.y
        convert ((h1.const_mul ((a.x - X₀) * a.y)).add
          (((h1.pow 2).const_mul (a.x - X₀ + k * a.y)).div_const 2)).add
          (((h1.pow 3).const_mul k).div_const 3) using 1
        rw [hc]; push_cast; ring) (Continuous.intervalIntegrable (by simp only [hc]; fun_prop) _ _)
  rw [h]
  have hbx : b.x = a.x + k * (b.y - a.y) := by rw [hkd]; ring
  rw [hbx]; ring

/-! ## The whole ring -/

namespace RawPolygon

variable (P : RawPolygon)

/-- `∑ (x_i + x_{i+1}) (x_i y_{i+1} - x_{i+1} y_i)`. -/
def momentX : ℝ :=
  ∑ i, ((P.vertex i).x + (P.vertex (P.next i)).x) * cross (P.vertex i) (P.vertex (P.next i))

/-- `∑ (y_i + y_{i+1}) (x_i y_{i+1} - x_{i+1} y_i)`. -/
def momentY : ℝ :=
  ∑ i, ((P.vertex i).y + (P.vertex (P.next i)).y) * cross (P.vertex i) (P.vertex (P.next i))

/-- The centre of mass, for a ring whose shoelace sum is not zero. -/
noncomputable def centreOfMass : Point2D :=
  Point2D.mk (P.momentX / (3 * P.signedArea2)) (P.momentY / (3 * P.signedArea2))

/-- What a function changes by along the edges adds up to zero. -/
theorem sum_next_sub (f : Point2D → ℝ) : ∑ i, (f (P.vertex (P.next i)) - f (P.vertex i)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (finRotate P.n) fun i => f (P.vertex i)

section Integral

variable {M : ℝ} (hM : ∀ i, |(P.vertex i).x| < M ∧ |(P.vertex i).y| < M)
include hM

/-- Along one horizontal line. -/
theorem integral_x_mul_windingNumber (y : ℝ) :
    ∫ x in -M..M, x * (P.windingNumber (Point2D.mk x y) : ℝ) =
      ∑ i, crossSign (P.vertex i) (P.vertex (P.next i)) y *
        ((crossX (P.vertex i) (P.vertex (P.next i)) y ^ 2 - (-M) ^ 2) / 2) := by
  have bx := fun i => abs_lt.mp (hM i).1
  simp_rw [windingNumber_cast, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    show IntervalIntegrable (fun x : ℝ => x *
      (edgeContribution (Point2D.mk x y) (P.vertex i) (P.vertex (P.next i)) : ℝ)) volume (-M) M from
    (intervalIntegrable_edgeContribution_mk _ _ y _ _).continuousOn_mul continuousOn_id]
  exact Finset.sum_congr rfl fun i _ => integral_id_mul_edgeContribution_mk _ _ y
    (le_min (bx i).1.le (bx _).1.le) (max_le (bx i).2.le (bx _).2.le)

/-- **The first sum is six times the integral of `x`**, counted with the winding number. -/
theorem momentX_eq_integral :
    P.momentX = 6 * ∫ y in -M..M, ∫ x in -M..M, x * (P.windingNumber (Point2D.mk x y) : ℝ) := by
  have hy := fun i => abs_lt.mp (hM i).2
  have hcont : ∀ i, Continuous fun y =>
      (crossX (P.vertex i) (P.vertex (P.next i)) y ^ 2 - (-M) ^ 2) / 2 := fun i => by
    unfold crossX; fun_prop
  simp_rw [P.integral_x_mul_windingNumber hM]
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_crossSign_mul _ _ (hcont i) _ _,
    Finset.sum_congr rfl fun i _ => (integral_crossSign_mul _ _ (hcont i)
      (lt_min (hy i).1 (hy _).1) (max_le (hy i).2.le (hy _).2.le)).trans (integral_crossX_sq _ _ _)]
  have h1 := P.sum_next_sub fun p => p.x ^ 2 * p.y
  have h2 := P.sum_dy
  rw [momentX, ← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ = ∑ i, (3 * M ^ 2 * ((P.vertex (P.next i)).y - (P.vertex i).y) -
        ((P.vertex (P.next i)).x ^ 2 * (P.vertex (P.next i)).y -
          (P.vertex i).x ^ 2 * (P.vertex i).y)) :=
        Finset.sum_congr rfl fun i _ => by simp only [cross]; ring
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring

/-- Along one horizontal line. -/
theorem integral_y_mul_windingNumber (y : ℝ) :
    ∫ x in -M..M, y * (P.windingNumber (Point2D.mk x y) : ℝ) =
      ∑ i, crossSign (P.vertex i) (P.vertex (P.next i)) y *
        (y * (crossX (P.vertex i) (P.vertex (P.next i)) y - -M)) := by
  have bx := fun i => abs_lt.mp (hM i).1
  simp_rw [windingNumber_cast]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_edgeContribution_mk _ _ y _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_edgeContribution_mk _ _ y (le_min (bx i).1.le (bx _).1.le)
    (max_le (bx i).2.le (bx _).2.le)]
  ring

/-- **The second sum is six times the integral of `y`**, counted with the winding number. -/
theorem momentY_eq_integral :
    P.momentY = 6 * ∫ y in -M..M, ∫ x in -M..M, y * (P.windingNumber (Point2D.mk x y) : ℝ) := by
  have hy := fun i => abs_lt.mp (hM i).2
  have hcont : ∀ i, Continuous fun y =>
      y * (crossX (P.vertex i) (P.vertex (P.next i)) y - -M) := fun i => by
    unfold crossX; fun_prop
  simp_rw [P.integral_y_mul_windingNumber hM]
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_crossSign_mul _ _ (hcont i) _ _,
    Finset.sum_congr rfl fun i _ => (integral_crossSign_mul _ _ (hcont i)
      (lt_min (hy i).1 (hy _).1) (max_le (hy i).2.le (hy _).2.le)).trans (integral_mul_crossX _ _ _)]
  have h1 := P.sum_next_sub fun p => p.x * p.y ^ 2
  have h2 := P.sum_next_sub fun p => p.y ^ 2
  rw [momentY, ← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ = ∑ i, (-2 * ((P.vertex (P.next i)).x * (P.vertex (P.next i)).y ^ 2 -
        (P.vertex i).x * (P.vertex i).y ^ 2) -
          3 * M * ((P.vertex (P.next i)).y ^ 2 - (P.vertex i).y ^ 2)) :=
        Finset.sum_congr rfl fun i _ => by simp only [cross]; ring
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]; ring

variable (hA : P.signedArea2 ≠ 0)
include hA

/-- **The centre of mass times the area is the integral of the position**, east... -/
theorem centreOfMass_x_mul : P.centreOfMass.x *
    ∫ y in -M..M, ∫ x in -M..M, (P.windingNumber (Point2D.mk x y) : ℝ) =
      ∫ y in -M..M, ∫ x in -M..M, x * (P.windingNumber (Point2D.mk x y) : ℝ) := by
  have h1 := P.momentX_eq_integral hM
  have h2 := P.signedArea2_eq_integral hM
  have : P.centreOfMass.x = P.momentX / (3 * P.signedArea2) := by simp [centreOfMass]
  rw [this, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero three_ne_zero hA)]
  linear_combination (∫ y in -M..M, ∫ x in -M..M, (P.windingNumber (Point2D.mk x y) : ℝ)) * h1 -
    3 * (∫ y in -M..M, ∫ x in -M..M, x * (P.windingNumber (Point2D.mk x y) : ℝ)) * h2

/-- ...and north. -/
theorem centreOfMass_y_mul : P.centreOfMass.y *
    ∫ y in -M..M, ∫ x in -M..M, (P.windingNumber (Point2D.mk x y) : ℝ) =
      ∫ y in -M..M, ∫ x in -M..M, y * (P.windingNumber (Point2D.mk x y) : ℝ) := by
  have h1 := P.momentY_eq_integral hM
  have h2 := P.signedArea2_eq_integral hM
  have : P.centreOfMass.y = P.momentY / (3 * P.signedArea2) := by simp [centreOfMass]
  rw [this, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero three_ne_zero hA)]
  linear_combination (∫ y in -M..M, ∫ x in -M..M, (P.windingNumber (Point2D.mk x y) : ℝ)) * h1 -
    3 * (∫ y in -M..M, ∫ x in -M..M, y * (P.windingNumber (Point2D.mk x y) : ℝ)) * h2

end Integral

/-- **Moving the polygon moves its centre of mass along.** -/
theorem centreOfMass_translate (v : Point2D) (hA : P.signedArea2 ≠ 0) :
    (P.translate v).centreOfMass = P.centreOfMass + v := by
  have hc : ∀ p q : Point2D, cross (p + v) (q + v) =
      cross p q + (v.x * (q.y - p.y) - v.y * (q.x - p.x)) := fun p q => by
    simp only [cross, x_add, y_add]; ring
  have hx := P.sum_next_sub fun p => p.x
  have hy := P.sum_next_sub fun p => p.y
  have hxx := P.sum_next_sub fun p => p.x ^ 2
  have hyy := P.sum_next_sub fun p => p.y ^ 2
  have hxy := P.sum_next_sub fun p => p.x * p.y
  have hA2 : P.signedArea2 = ∑ i, cross (P.vertex i) (P.vertex (P.next i)) := rfl
  have h1 : (P.translate v).momentX = P.momentX + 3 * P.signedArea2 * v.x := by
    have e : (P.translate v).momentX = ∑ i : Fin P.n, ((P.vertex i + v).x +
        (P.vertex (P.next i) + v).x) * cross (P.vertex i + v) (P.vertex (P.next i) + v) := rfl
    rw [← sub_eq_zero, e, momentX, hA2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    simp only [hc, x_add]
    calc _ = ∑ i, (v.x * ((P.vertex (P.next i)).x * (P.vertex (P.next i)).y -
          (P.vertex i).x * (P.vertex i).y) - v.y * ((P.vertex (P.next i)).x ^ 2 - (P.vertex i).x ^ 2) +
          2 * v.x ^ 2 * ((P.vertex (P.next i)).y - (P.vertex i).y) -
          2 * v.x * v.y * ((P.vertex (P.next i)).x - (P.vertex i).x)) :=
          Finset.sum_congr rfl fun i _ => by simp only [cross]; ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.mul_sum, hx, hy, hxx, hxy]; ring
  have h2 : (P.translate v).momentY = P.momentY + 3 * P.signedArea2 * v.y := by
    have e : (P.translate v).momentY = ∑ i : Fin P.n, ((P.vertex i + v).y +
        (P.vertex (P.next i) + v).y) * cross (P.vertex i + v) (P.vertex (P.next i) + v) := rfl
    rw [← sub_eq_zero, e, momentY, hA2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    simp only [hc, y_add]
    calc _ = ∑ i, (v.x * ((P.vertex (P.next i)).y ^ 2 - (P.vertex i).y ^ 2) -
          v.y * ((P.vertex (P.next i)).x * (P.vertex (P.next i)).y -
          (P.vertex i).x * (P.vertex i).y) +
          2 * v.x * v.y * ((P.vertex (P.next i)).y - (P.vertex i).y) -
          2 * v.y ^ 2 * ((P.vertex (P.next i)).x - (P.vertex i).x)) :=
          Finset.sum_congr rfl fun i _ => by simp only [cross]; ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.mul_sum, hx, hy, hyy, hxy]; ring
  have h3 : 3 * P.signedArea2 ≠ 0 := mul_ne_zero three_ne_zero hA
  rw [centreOfMass, signedArea2_translate, h1, h2, centreOfMass]
  apply Point2D.ext <;> simp only [x_mk, y_mk, x_add, y_add] <;> field_simp

/-- **For a triangle the centre of mass is the mean of the vertices.** -/
theorem centreOfMass_triangle (a b c : Point2D) (hA : (ofList [a, b, c]).signedArea2 ≠ 0) :
    (ofList [a, b, c]).centreOfMass = Point2D.mk ((a.x + b.x + c.x) / 3) ((a.y + b.y + c.y) / 3) := by
  have e : ∀ f : Point2D → Point2D → ℝ, ∑ i, f ((ofList [a, b, c]).vertex i)
      ((ofList [a, b, c]).vertex ((ofList [a, b, c]).next i)) = f a b + f b c + f c a := fun f => by
    change ∑ i : Fin 3, _ = _
    rw [Fin.sum_univ_three]; rfl
  have h0 := e cross
  have h1 := e fun p q => (p.x + q.x) * cross p q
  have h2 := e fun p q => (p.y + q.y) * cross p q
  change (ofList [a, b, c]).signedArea2 = _ at h0
  change (ofList [a, b, c]).momentX = _ at h1
  change (ofList [a, b, c]).momentY = _ at h2
  rw [centreOfMass]
  apply Point2D.ext
  · rw [x_mk, x_mk, div_eq_iff (mul_ne_zero three_ne_zero hA), h0, h1]; simp only [cross]; ring
  · rw [y_mk, y_mk, div_eq_iff (mul_ne_zero three_ne_zero hA), h0, h2]; simp only [cross]; ring

end RawPolygon

end ComputationalGeometry
