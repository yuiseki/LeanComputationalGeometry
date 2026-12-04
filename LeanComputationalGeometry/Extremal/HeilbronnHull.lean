import LeanComputationalGeometry.Extremal.Heilbronn
import LeanComputationalGeometry.Extremal.HeilbronnFour
import LeanComputationalGeometry.Extremal.Ear

/-!
# Heilbronn upper bounds from the hull vertex count

For `n ≥ 3` points with every triangle of area at least `b > 0` and `h` hull
vertices, two bounds hold at once:

* the triangulation has `2n − h − 2` interior-disjoint triangles inside the
  region (`le_of_hullCount`), so `b ≤ area / (2n − h − 2)`;
* the `h` hull vertices form a convex polygon (`exists_hull_chain`), which
  has an ear of small area: `b ≤ 8/h²` in the unit square (L1 perimeter at
  most 4) and `b ≤ 9/(2h²)` in the unit triangle (perimeter at most 3 in the
  hexagonal norm `N(u) = (|u.x| + |u.y| + |u.x + u.y|)/2`, whose unit ball is
  the difference body of the triangle, with `|det(u, v)| ≤ N(u) N(v)`).

Few hull vertices make the first bound small and many make the second small,
so `b ≤ max_h min(1/(2n − h − 2), 8/h²)` in the square. This is below
`1/(n − 1)` from `n = 10` on, and of order `1/(2n)`.
-/

namespace ComputationalGeometry.Heilbronn

open MeasureTheory Set Point2D Finset

/-- The hexagonal norm adapted to the triangle `(0,0), (1,0), (0,1)`. -/
noncomputable def hexn (u : Point2D) : ℝ := (|u.x| + |u.y| + |u.x + u.y|) / 2

theorem hexn_nonneg (u : Point2D) : 0 ≤ hexn u := by unfold hexn; positivity

theorem abs_cross_le_hexn (u v : Point2D) : |cross u v| ≤ hexn u * hexn v := by
  have key : ∀ a b : ℝ, |a| ≤ (|a| + |b| + |a + b|) / 2 ∧ |b| ≤ (|a| + |b| + |a + b|) / 2 ∧
      |a + b| ≤ (|a| + |b| + |a + b|) / 2 := by
    intro a b
    have h1 : |a| ≤ |a + b| + |b| := by
      have := abs_sub (a + b) b; simp only [add_sub_cancel_right] at this; exact this
    have h2 : |b| ≤ |a + b| + |a| := by
      have := abs_sub (a + b) a; simp only [add_sub_cancel_left] at this; exact this
    have h3 : |a + b| ≤ |a| + |b| := abs_add_le a b
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := key u.x u.y
  obtain ⟨b1, b2, b3⟩ := key v.x v.y
  unfold cross hexn
  exact abs_det_le_mul a1 a2 a3 b1 b2 b3

/-- **A small ear for any norm-like length.** If `|det(u, v)| ≤ N(u) N(v)`, a
closed polygon with perimeter at most `L` in `N` has three consecutive vertices
spanning area at most `L² / (2 n²)`. -/
theorem exists_small_ear_of (N : Point2D → ℝ) (hN0 : ∀ u, 0 ≤ N u)
    (hN : ∀ u v, |cross u v| ≤ N u * N v) {n : ℕ} [NeZero n] (v : Fin n → Point2D) {L : ℝ}
    (hL : ∑ i, N (v (i + 1) - v i) ≤ L) :
    ∃ i : Fin n, |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ L ^ 2 / (2 * n ^ 2) := by
  set ℓ : Fin n → ℝ := fun i => N (v (i + 1) - v i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum : ∑ i, (ℓ i + ℓ (i + 1)) ≤ 2 * L := by
    rw [sum_add_distrib]
    have : ∑ i, ℓ (i + 1) = ∑ i, ℓ i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [this]; linarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)), ℓ i + ℓ (i + 1) ≤ 2 * L / n := by
    by_contra hcon
    push Not at hcon
    have : ∑ _i : Fin n, 2 * L / n < ∑ i, (ℓ i + ℓ (i + 1)) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => hcon i (mem_univ _)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    field_simp at this
    linarith
  refine ⟨i, ?_⟩
  have hcross : orient (v i) (v (i + 1)) (v (i + 1 + 1)) =
      cross (v (i + 1) - v i) (v (i + 1 + 1) - v (i + 1)) := by
    simp only [orient_def, cross, x_sub, y_sub]; ring
  have h1 : |orient (v i) (v (i + 1)) (v (i + 1 + 1))| ≤ ℓ i * ℓ (i + 1) := by
    rw [hcross]; exact hN _ _
  have h2 : ℓ i * ℓ (i + 1) ≤ ((ℓ i + ℓ (i + 1)) / 2) ^ 2 := by
    nlinarith [sq_nonneg (ℓ i - ℓ (i + 1))]
  have hpos : 0 ≤ ℓ i + ℓ (i + 1) := add_nonneg (hN0 _) (hN0 _)
  have h3 : ((ℓ i + ℓ (i + 1)) / 2) ^ 2 ≤ (L / n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ two_pos]
    calc ℓ i + ℓ (i + 1) ≤ 2 * L / n := hi
      _ = L / n * 2 := by ring
  calc |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ (L / n) ^ 2 / 2 := by linarith
    _ = L ^ 2 / (2 * n ^ 2) := by field_simp

/-- A convex polygon in the unit triangle has hexagonal perimeter at most 3. -/
theorem hexn_perimeter_le {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) (hT : ∀ i, V i ∈ unitTriangle) :
    ∑ i, hexn (V (i + 1) - V i) ≤ 3 := by
  obtain ⟨s1, M1, h1, e1⟩ := sum_abs_lf_eq hn hV 1 0
  obtain ⟨s2, M2, h2, e2⟩ := sum_abs_lf_eq hn hV 0 1
  obtain ⟨s3, M3, h3, e3⟩ := sum_abs_lf_eq hn hV 1 1
  simp only [lf, one_mul, zero_mul, add_zero, zero_add] at h1 e1 h2 e2 h3 e3
  have hsum : ∑ i, hexn (V (i + 1) - V i) =
      ((∑ i, |(V (i + 1)).x - (V i).x|) + (∑ i, |(V (i + 1)).y - (V i).y|) +
        (∑ i, |((V (i + 1)).x + (V (i + 1)).y) - ((V i).x + (V i).y)|)) / 2 := by
    simp only [hexn, x_sub, y_sub, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  rw [hsum, e1, e2, e3]
  have mem : ∀ i, 0 ≤ (V i).x ∧ 0 ≤ (V i).y ∧ (V i).x + (V i).y ≤ 1 := fun i => by
    obtain ⟨a, b, c⟩ := hT i
    exact ⟨by simpa [Point2D.x] using a, by simpa [Point2D.y] using b,
      by simpa [Point2D.x, Point2D.y] using c⟩
  have := mem s1; have := mem M1; have := mem s2; have := mem M2; have := mem s3; have := mem M3
  linarith

/-- **A small ear of a convex chain in the unit triangle**: area at most
`9 / (2 n²)`. -/
theorem exists_small_triangle_of_convexChain_tri {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D}
    (hc : ConvexChain x) (hT : ∀ i, x i ∈ unitTriangle) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ (3 : ℝ) ^ 2 / (2 * n ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ, hconv⟩ := hc.exists_seq hn
  obtain ⟨i, hi⟩ := exists_small_ear_of hexn hexn_nonneg abs_cross_le_hexn (x ∘ σ)
    (hexn_perimeter_le hn hconv fun i => hT (σ i))
  obtain ⟨d1, d2, d3⟩ := fin_three_consecutive hn i
  exact ⟨σ i, σ (i + 1), σ (i + 1 + 1), hσ.ne d1, hσ.ne d3, hσ.ne d2, hi⟩

theorem noThreeCollinear_of_spread {K : Set Point2D} {n : ℕ} {b : ℝ} (hb : 0 < b)
    {x : Fin n → Point2D} (h : IsSpread K b x) : NoThreeCollinear x :=
  fun i j k hij hik hjk h0 => by
    have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, h0, abs_zero, zero_div] at this
    linarith

theorem hullCount_le' {n : ℕ} (x : Fin n → Point2D) : hullCount x ≤ n := by
  classical
  unfold hullCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem IsSpread.comp {K : Set Point2D} {n m : ℕ} {b : ℝ} {x : Fin n → Point2D}
    (h : IsSpread K b x) {σ : Fin m → Fin n} (hσ : Function.Injective σ) :
    IsSpread K b (x ∘ σ) :=
  ⟨fun _ => h.1 _, fun _ _ _ hij hjk hik => h.2 _ _ _ (hσ.ne hij) (hσ.ne hjk) (hσ.ne hik)⟩

/-- **Both bounds in the square.** -/
theorem square_le_hull {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitSquare b x) :
    3 ≤ hullCount x ∧ hullCount x ≤ n ∧ b ≤ 1 / (2 * n - hullCount x - 2 : ℕ) ∧
      b ≤ 8 / (hullCount x : ℝ) ^ 2 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  refine ⟨h3, hullCount_le' x, ?_, ?_⟩
  · have := le_of_hullCount convex_unitSquare (by rw [volume_unitSquare]; simp) hn hb h
    rwa [volume_unitSquare, ENNReal.toReal_one] at this
  · obtain ⟨σ, hσ, ⟨hc, _⟩⟩ := exists_hull_chain x hn hx
    exact le_of_convexChain subset_rfl h3 (h.comp hσ) hc

/-- **Both bounds in the triangle** (absolute areas; the triangle has area `1/2`). -/
theorem triangle_le_hull {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitTriangle b x) :
    3 ≤ hullCount x ∧ hullCount x ≤ n ∧ b ≤ 1 / (2 * n - hullCount x - 2 : ℕ) / 2 ∧
      b ≤ 9 / (hullCount x : ℝ) ^ 2 / 2 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  refine ⟨h3, hullCount_le' x, ?_, ?_⟩
  · have := le_of_hullCount convex_unitTriangle (by rw [volume_unitTriangle]; simp) hn hb h
    rw [volume_unitTriangle, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at this
    calc b ≤ 1 / 2 / (2 * n - hullCount x - 2 : ℕ) := this
      _ = _ := by ring
  · obtain ⟨σ, hσ, ⟨hc, _⟩⟩ := exists_hull_chain x hn hx
    obtain ⟨i, j, k, hij, hik, hjk, hs⟩ :=
      exists_small_triangle_of_convexChain_tri h3 hc (fun i => h.1 (σ i))
    calc b ≤ heilbronnArea ((x ∘ σ) i) ((x ∘ σ) j) ((x ∘ σ) k) :=
          (h.comp hσ).2 i j k hij hjk hik
      _ = |orient ((x ∘ σ) i) ((x ∘ σ) j) ((x ∘ σ) k)| / 2 := heilbronnArea_eq_orient _ _ _
      _ ≤ _ := hs
      _ = _ := by ring

/-- The arithmetic step: `b ≤ 1/A` or `b ≤ c/h²`, with a finite check. -/
theorem le_of_check {b : ℝ} {A h p q c : ℕ} (hA : 0 < A) (hh : 0 < h) (hq : 0 < q)
    (h1 : b ≤ 1 / (A : ℝ)) (h2 : b ≤ c / (h : ℝ) ^ 2) (hc : q ≤ p * A ∨ c * q ≤ p * (h * h)) :
    b ≤ (p : ℝ) / q := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases hc with hc | hc
  · refine h1.trans ?_
    rw [div_le_div_iff₀ hA' hq']
    have : (q : ℝ) ≤ p * A := by exact_mod_cast hc
    linarith
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hq']
    have : (c : ℝ) * q ≤ p * (h * h) := by exact_mod_cast hc
    nlinarith

/-- **`H(n) ≤ p/q` from a finite check over the hull vertex count.** -/
theorem square_upperBound_hull {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 8 * q ≤ p * (h * h)) :
    UpperBound unitSquare n ((p : ℝ) / q) := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  obtain ⟨h3, hle, h1, h2⟩ := square_le_hull hn hb hs
  exact le_of_check (by omega) (by omega) hq h1 (by exact_mod_cast h2)
    (hcheck _ (Finset.mem_Icc.mpr ⟨h3, hle⟩))

/-- **`Δ(n) ≤ p/q` from a finite check over the hull vertex count** (as a
fraction of the triangle's area). -/
theorem triangle_upperBound_hull {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 9 * q ≤ p * (h * h)) :
    UpperBound unitTriangle n ((p : ℝ) / q / 2) := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  obtain ⟨h3, hle, h1, h2⟩ := triangle_le_hull hn hb hs
  have := le_of_check (b := 2 * b) (by omega) (by omega) hq (by linarith)
    (by push_cast at h2 ⊢; linarith) (hcheck _ (Finset.mem_Icc.mpr ⟨h3, hle⟩))
  linarith

/-- `H(10) ≤ 1/10`, below the `1/9` of Goldberg (1972). -/
theorem square_upper_10 : UpperBound unitSquare 10 ((1 : ℕ) / (10 : ℕ) : ℝ) :=
  square_upperBound_hull (by norm_num) (by norm_num) (by decide)

/-- `H(36) ≤ 1/50`, below the `1/35` of Goldberg (1972). -/
theorem square_upper_36 : UpperBound unitSquare 36 ((1 : ℕ) / (50 : ℕ) : ℝ) :=
  square_upperBound_hull (by norm_num) (by norm_num) (by decide)

/-- `Δ(9) ≤ 1/8`. -/
theorem triangle_upper_9 : UpperBound unitTriangle 9 ((1 : ℕ) / (8 : ℕ) / 2 : ℝ) :=
  triangle_upperBound_hull (by norm_num) (by norm_num) (by decide)

end ComputationalGeometry.Heilbronn
