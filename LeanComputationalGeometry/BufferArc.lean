import LeanComputationalGeometry.Buffer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# How far is a buffer with straight pieces from the round one?

Programs replace the arcs of a buffer by chords between points of the arc.

* `mem_convexHull_sector`: between two points of the circle of radius `r` whose directions differ by at
  most `2 h`, **the chord keeps at least the distance `r cos h` from the centre**. This holds for each
  piece of an arc by itself, so the pieces need not be equal.
* `closedBall_subset_roundPolygon`, `roundPolygon_subset_closedBall`: the regular polygon with `n`
  corners on the circle lies between the disks of radius `r cos (π / n)` and `r`.
* `buffer_subset_polyBuffer`, `polyBuffer_subset_buffer`: so **the buffer made with this polygon lies
  between the round buffers by `r cos (π / n)` and by `r`**.
* `arc_error_le`, `arc_error_le_of_steps`: what is missing is at most `r π² / (2 n²)`, and this is at most
  `ε` once `n ≥ π √(r / (2 ε))`.
* `arc_piece_lt`, `corner_error_le`: a program that aims at pieces of the angle `q` and rounds their number
  to the nearest whole number may make pieces of almost `3 q / 2`. **At a corner the error can then be
  more than twice that of a full circle**: with `m` pieces to a quarter turn it is at most
  `9 π² r / (128 m²)`, against `π² r / (32 m²)`.
* `midpoint_not_mem_roundPolygon`: the bound `r cos (π / n)` cannot be improved.
-/

namespace ComputationalGeometry

open Point2D Set Real

/-- The point at distance `r` from the origin in the direction `t`. -/
noncomputable def polar (r t : ℝ) : Point2D := mk (r * cos t) (r * sin t)

theorem dist_zero_eq (p : Point2D) : dist p 0 = √(p.x ^ 2 + p.y ^ 2) := by
  rw [dist_eq_sqrt_sqDist]; simp [sqDist]

theorem dist_polar_zero {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : dist (polar r t) 0 = r := by
  rw [dist_zero_eq, polar, x_mk, y_mk, show (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * sin_sq_add_cos_sq t, sqrt_sq hr]

theorem exists_polar (p : Point2D) : ∃ t, p = polar (dist p 0) t := by
  refine ⟨Complex.arg ⟨p.x, p.y⟩, ?_⟩
  have e : dist p 0 = ‖(⟨p.x, p.y⟩ : ℂ)‖ := by
    rw [dist_zero_eq, Complex.norm_def, Complex.normSq_mk]; ring_nf
  rw [e, polar]
  apply Point2D.ext
  · rw [x_mk, Complex.norm_mul_cos_arg]
  · rw [y_mk, Complex.norm_mul_sin_arg]

theorem add_three_mem {C : Set Point2D} (hC : Convex ℝ C) {u v w : Point2D} (hu : u ∈ C) (hv : v ∈ C)
    (hw : w ∈ C) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    α • u + β • v + γ • w ∈ C := by
  have := hC.sum_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![u, v, w])
    (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using h)
    (fun i _ => by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_three] using this

/-- **A chord keeps at least the distance `r cos h` from the centre**, when its ends are at most `2 h`
apart in direction: what is nearer to the centre lies in the triangle. -/
theorem mem_convexHull_sector {r ρ a b t h : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hab : a < b)
    (hh : b - a ≤ 2 * h) (hh2 : h < π / 2) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r * cos h) :
    polar ρ t ∈ convexHull ℝ {0, polar r a, polar r b} := by
  have hpi := pi_pos
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, hh2⟩
  have hr : 0 ≤ r := by
    by_contra hr
    nlinarith
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (t - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- the sum of the two weights
  have hsum : ρ * (sin (b - t) + sin (t - a)) ≤ r * sin (b - a) := by
    have e1 : sin (b - t) + sin (t - a) = 2 * sin ((b - a) / 2) * cos ((b + a) / 2 - t) := by
      have e3 := sin_add ((b - a) / 2) ((b + a) / 2 - t)
      have e4 := sin_sub ((b - a) / 2) ((b + a) / 2 - t)
      rw [show (b - a) / 2 + ((b + a) / 2 - t) = b - t by ring] at e3
      rw [show (b - a) / 2 - ((b + a) / 2 - t) = t - a by ring] at e4
      rw [e3, e4]; ring
    have e2 : sin (b - a) = 2 * sin ((b - a) / 2) * cos ((b - a) / 2) := by
      rw [← sin_two_mul]; ring_nf
    have h3 : 0 < sin ((b - a) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h4 : cos h ≤ cos ((b - a) / 2) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h5 : ρ * cos ((b + a) / 2 - t) ≤ r * cos ((b - a) / 2) :=
      (mul_le_of_le_one_right hρ (cos_le_one _)).trans
        (hρr.trans (mul_le_mul_of_nonneg_left h4 hr))
    rw [e1, e2]
    nlinarith
  rcases hr.eq_or_lt with rfl | hr
  · have : ρ = 0 := le_antisymm (by simpa using hρr) hρ
    subst this
    refine subset_convexHull ℝ _ (Or.inl ?_)
    apply Point2D.ext <;> simp [polar]
  have hrs := mul_pos hr hs
  have key : polar ρ t = (1 - ρ * (sin (b - t) + sin (t - a)) / (r * sin (b - a))) • (0 : Point2D) +
      (ρ * sin (b - t) / (r * sin (b - a))) • polar r a +
      (ρ * sin (t - a) / (r * sin (b - a))) • polar r b := by
    have hs' := hs.ne'
    apply Point2D.ext
    · simp only [polar, x_mk, x_add, x_smul, smul_zero, zero_add]
      field_simp
      simp only [sin_sub]
      ring
    · simp only [polar, y_mk, y_add, y_smul, smul_zero, zero_add]
      field_simp
      simp only [sin_sub]
      ring
  rw [key]
  have hC := convex_convexHull ℝ ({0, polar r a, polar r b} : Set Point2D)
  have m : ∀ q ∈ ({0, polar r a, polar r b} : Set Point2D), q ∈ convexHull ℝ {0, polar r a, polar r b} :=
    fun q hq => subset_convexHull ℝ _ hq
  refine add_three_mem hC (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) ?_ ?_ ?_ ?_
  · rw [sub_nonneg, div_le_one hrs]; exact hsum
  · positivity
  · positivity
  · field_simp; ring

/-- The regular polygon with corners in the directions `2 π k / n` on the circle of radius `r`.
The corners repeat after `n`. -/
noncomputable def roundPolygon (r : ℝ) (n : ℕ) : Set Point2D :=
  convexHull ℝ (range fun k : ℤ => polar r (2 * π * k / n))

theorem roundPolygon_subset_closedBall {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    roundPolygon r n ⊆ Metric.closedBall 0 r :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact (dist_polar_zero hr _).le) (convex_closedBall _ _)

/-- The centre is the mean of the corners. -/
theorem zero_mem_roundPolygon (r : ℝ) {n : ℕ} (hn : 2 ≤ n) : (0 : Point2D) ∈ roundPolygon r n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hg := (Complex.isPrimitiveRoot_exp n (by lia)).geom_sum_eq_zero (by lia)
  have hp : ∀ k : ℕ, Complex.exp (2 * π * Complex.I / n) ^ k =
      ⟨cos (2 * π * k / n), sin (2 * π * k / n)⟩ := fun k => by
    rw [← Complex.exp_nat_mul,
      show (k : ℂ) * (2 * π * Complex.I / n) = ((2 * π * k / n : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _
  simp only [hp] at hg
  have hre := congrArg Complex.re hg
  have him := congrArg Complex.im hg
  rw [Complex.re_sum] at hre
  rw [Complex.im_sum] at him
  have h := (convex_convexHull ℝ (range fun k : ℤ => polar r (2 * π * k / n))).sum_mem
    (t := Finset.range n) (w := fun _ => (1 / n : ℝ)) (z := fun k => polar r (2 * π * (k : ℤ) / n))
    (fun _ _ => by positivity) (by simp [hn0]) (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
  change (0 : Point2D) ∈ convexHull ℝ (range fun k : ℤ => polar r (2 * π * k / n))
  convert h using 1
  rw [← Finset.smul_sum]
  have hx : ∀ s : Finset ℕ, ∀ f : ℕ → Point2D, (∑ k ∈ s, f k).x = ∑ k ∈ s, (f k).x :=
    fun s f => by induction s using Finset.cons_induction <;> simp_all
  have hy : ∀ s : Finset ℕ, ∀ f : ℕ → Point2D, (∑ k ∈ s, f k).y = ∑ k ∈ s, (f k).y :=
    fun s f => by induction s using Finset.cons_induction <;> simp_all
  apply Point2D.ext
  · simp only [x_smul, hx, polar, x_mk, ← Finset.mul_sum, Int.cast_natCast]
    rw [hre]; simp
  · simp only [y_smul, hy, polar, y_mk, ← Finset.mul_sum, Int.cast_natCast]
    rw [him]; simp

/-- **The polygon contains the disk of radius `r cos (π / n)`.** -/
theorem closedBall_subset_roundPolygon {r : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    Metric.closedBall 0 (r * cos (π / n)) ⊆ roundPolygon r n := by
  intro p hp
  have hn0 : (0 : ℝ) < n := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := pi_pos
  obtain ⟨t, ht⟩ := exists_polar p
  set k : ℤ := ⌊t * n / (2 * π)⌋
  have h1 : 2 * π * k / n ≤ t := by
    have := Int.floor_le (t * n / (2 * π))
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hn0]; linarith
  have h2 : t ≤ 2 * π * (k + 1 : ℤ) / n := by
    have := (Int.lt_floor_add_one (t * n / (2 * π))).le
    rw [div_le_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hn0]; push_cast; linarith
  have h3 : 2 * π * (k + 1 : ℤ) / n - 2 * π * k / n = 2 * (π / n) := by push_cast; ring
  have h4 : π / n < π / 2 := by
    apply div_lt_div_of_pos_left hpi two_pos; linarith
  have h5 : 0 < π / n := by positivity
  have h6 := mem_convexHull_sector h1 h2 (by linarith) h3.le h4 dist_nonneg hp
  rw [ht]
  refine convexHull_min ?_ (convex_convexHull ℝ _) h6
  -- the centre lies in the polygon too
  have hv : ∀ j : ℤ, polar r (2 * π * j / n) ∈ roundPolygon r n :=
    fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
  rintro q (rfl | rfl | rfl)
  · exact zero_mem_roundPolygon r (by lia)
  · exact hv k
  · exact hv (k + 1)

/-- The buffer made with the polygon instead of the disk. -/
def polyBuffer (r : ℝ) (n : ℕ) (S : Set Point2D) : Set Point2D :=
  {p | ∃ q ∈ S, p - q ∈ roundPolygon r n}

/-- **The buffer with straight pieces lies inside the round one**, -/
theorem polyBuffer_subset_buffer {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (S : Set Point2D) :
    polyBuffer r n S ⊆ buffer r S := fun p ⟨q, hq, h⟩ =>
  ⟨q, hq, by simpa [dist_eq_norm] using roundPolygon_subset_closedBall hr n h⟩

/-- **and contains the round one by `r cos (π / n)`.** -/
theorem buffer_subset_polyBuffer {r : ℝ} {n : ℕ} (hn : 3 ≤ n) (S : Set Point2D) :
    buffer (r * cos (π / n)) S ⊆ polyBuffer r n S := fun p ⟨q, hq, h⟩ =>
  ⟨q, hq, closedBall_subset_roundPolygon hn (by simpa [dist_eq_norm] using h)⟩

/-- **What is missing is at most `r π² / (2 n²)`.** -/
theorem arc_error_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r - r * cos (π / n) ≤ r * π ^ 2 / (2 * n ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := π / n)) hr
  have e : r * (1 - (π / n) ^ 2 / 2) = r - r * π ^ 2 / (2 * n ^ 2) := by rw [div_pow]; ring
  linarith

/-- **How many corners are enough for the error `ε`.** -/
theorem arc_error_le_of_steps {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) {n : ℕ} (hn0 : 0 < n)
    (hn : π * √(r / (2 * ε)) ≤ n) : r - r * cos (π / n) ≤ ε := by
  refine (arc_error_le hr n).trans ?_
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow, sq_sqrt (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  have h2 : π ^ 2 * (r / (2 * ε)) * (2 * ε) = π ^ 2 * r := by field_simp
  nlinarith

/-- **Rounding the number of pieces**: an arc of angle `T`, cut into `⌊T / q + 1 / 2⌋` equal pieces, or left
as one piece if this is zero, has pieces shorter than `3 q / 2`. -/
theorem arc_piece_lt {T q : ℝ} (hq : 0 < q) :
    T / (max 1 ⌊T / q + 1 / 2⌋₊ : ℕ) < 3 / 2 * q := by
  have h := Nat.lt_floor_add_one (T / q + 1 / 2)
  set N := ⌊T / q + 1 / 2⌋₊
  have h1 : T < (N + 1 / 2) * q := by
    rw [← div_lt_iff₀ hq]; linarith
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0] at h1 ⊢
    norm_num at h1 ⊢
    linarith
  · have h2 : (1 : ℝ) ≤ N := by exact_mod_cast h0
    rw [max_eq_right h0, div_lt_iff₀ (by linarith)]
    nlinarith

/-- **The error at a corner**, with `m` pieces aimed at for a quarter turn. Here `T` is the angle of the
arc, and half a piece is the `h` of `mem_convexHull_sector`. -/
theorem corner_error_le {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) {m : ℕ} (hm : 0 < m) :
    r - r * cos (T / (max 1 ⌊T / (π / (2 * m)) + 1 / 2⌋₊ : ℕ) / 2) ≤ 9 * π ^ 2 * r / (128 * m ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := arc_piece_lt (T := T) (q := π / (2 * m)) (by positivity)
  set d := T / (max 1 ⌊T / (π / (2 * m)) + 1 / 2⌋₊ : ℕ)
  have hd : 0 ≤ d := by positivity
  have h1 := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := d / 2)) hr
  have h2 : d ^ 2 ≤ (3 / 2 * (π / (2 * m))) ^ 2 := pow_le_pow_left₀ hd h.le 2
  have h3 := mul_le_mul_of_nonneg_left h2 hr
  have e : r * (3 / 2 * (π / (2 * m))) ^ 2 / 8 = 9 * π ^ 2 * r / (128 * m ^ 2) := by field_simp; ring
  linarith

/-- **The bound cannot be improved**: in the direction of the middle of a chord, no point farther than
`r cos (π / n)` belongs to the polygon. -/
theorem midpoint_not_mem_roundPolygon {r ρ : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (hρ : r * cos (π / n) < ρ) : polar ρ (π / n) ∉ roundPolygon r n := by
  intro hmem
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ∀ k : ℤ, cos (2 * π * k / n - π / n) ≤ cos (π / n) := by
    intro k
    have hpi := pi_pos
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hk := Int.emod_add_mul_ediv k n
    have h0 := Int.emod_nonneg k hnZ.ne'
    have h1 := Int.emod_lt_of_pos k hnZ
    set m := k % n
    set q := k / n
    have hkR : (k : ℝ) = m + n * q := by exact_mod_cast hk.symm
    have e : 2 * π * k / n - π / n = (2 * m - 1) * (π / n) + q * (2 * π) := by
      rw [hkR]; field_simp; ring
    rw [e, cos_add_int_mul_two_pi]
    have hd : 0 < π / n := by positivity
    have hnd : n * (π / n) = π := by field_simp
    rcases h0.eq_or_lt with hm | hm
    · rw [← hm, show (2 * ((0 : ℤ) : ℝ) - 1) * (π / n) = -(π / n) by push_cast; ring, cos_neg]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h1
    have h2 : π / n ≤ (2 * m - 1) * (π / n) := by nlinarith
    have h3 : (2 * m - 1) * (π / n) ≤ 2 * π - π / n := by nlinarith
    rcases le_total ((2 * m - 1) * (π / n)) π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi hd.le h h2
    · rw [← cos_two_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi hd.le (by linarith) (by linarith)
  have hconv : Convex ℝ {q : Point2D | q.x * cos (π / n) + q.y * sin (π / n) ≤ r * cos (π / n)} := by
    intro p hp q hq s t hs ht hst
    simp only [mem_ofPred_eq, x_add, y_add, x_smul, y_smul] at hp hq ⊢
    have e : r * cos (π / n) = s * (r * cos (π / n)) + t * (r * cos (π / n)) := by
      rw [← add_mul, hst, one_mul]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hp hs, mul_le_mul_of_nonneg_left hq ht]
  have h := convexHull_min (fun q => ?_) hconv hmem
  · simp only [polar, mem_ofPred_eq, x_mk, y_mk] at h
    have e : ρ * cos (π / n) * cos (π / n) + ρ * sin (π / n) * sin (π / n) = ρ := by
      linear_combination ρ * sin_sq_add_cos_sq (π / n)
    linarith
  · rintro ⟨k, rfl⟩
    simp only [polar, mem_ofPred_eq, x_mk, y_mk]
    have := mul_le_mul_of_nonneg_left (hc k) hr
    rw [cos_sub] at this
    linarith

end ComputationalGeometry
