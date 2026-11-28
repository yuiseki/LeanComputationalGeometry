import LeanComputationalGeometry.Exact
import LeanComputationalGeometry.Transform

/-!
# Symbolic perturbation (Simulation of Simplicity)

Degenerate inputs (three collinear points) make the orientation test return `0`. Simulation of
Simplicity replaces each input point `p_i` by `p_i + ε (i, i²)`, a point moved along the moment
curve by an infinitesimal `ε`, and answers with the sign the test has for all small enough
`ε > 0`. The perturbed orientation is a polynomial in `ε`,

```
orient (a + ε A) (b + ε B) (c + ε C) = c₀ + c₁ ε + c₂ ε²,
```

with `c₀ = orient a b c` and `c₂ = orient A B C = (j - i)(k - i)(k - j)` (`orient_pert`,
`sosCoeff₂_eq`), which is nonzero for distinct indices. The symbolic answer is the sign of the
first nonzero coefficient (`orientSoS`), computed exactly on integers.

* `orientSoS_ne_zero`: for distinct indices the answer is never `0`: no degeneracy survives;
* `orientSoS_of_ne_zero`: when the unperturbed test is not `0`, the answer is its sign: the
  perturbation changes only degenerate answers;
* `orientSoS_spec`: the answer is the sign of the perturbed orientation for every `ε` in some
  interval `(0, ε₀)` (the limit semantics);
* `orientSoS_swap₁₂`: swapping two (point, index) pairs negates it, as for `orient`.
-/

namespace ComputationalGeometry

open Point2D

/-- The point `a` moved by `ε` along the moment curve at index `i`. -/
noncomputable def pert (a : IPoint) (i : ℕ) (ε : ℝ) : Point2D :=
  a.toPoint2D + ε • Point2D.mk (i : ℝ) ((i : ℝ) ^ 2)

/-- The coefficient of `ε`. -/
def sosCoeff₁ (a : IPoint) (i : ℕ) (b : IPoint) (j : ℕ) (c : IPoint) (k : ℕ) : ℤ :=
  (b.x - a.x) * ((k : ℤ) ^ 2 - (i : ℤ) ^ 2) - (b.y - a.y) * ((k : ℤ) - i) +
    ((j : ℤ) - i) * (c.y - a.y) - ((j : ℤ) ^ 2 - (i : ℤ) ^ 2) * (c.x - a.x)

/-- The coefficient of `ε²`. -/
def sosCoeff₂ (i j k : ℕ) : ℤ :=
  ((j : ℤ) - i) * ((k : ℤ) ^ 2 - (i : ℤ) ^ 2) - ((j : ℤ) ^ 2 - (i : ℤ) ^ 2) * ((k : ℤ) - i)

theorem sosCoeff₂_eq (i j k : ℕ) : sosCoeff₂ i j k = ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) := by
  unfold sosCoeff₂; ring

theorem sosCoeff₂_ne_zero {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sosCoeff₂ i j k ≠ 0 := by
  rw [sosCoeff₂_eq]
  have h1 : ((j : ℤ) - i) ≠ 0 := by omega
  have h2 : ((k : ℤ) - i) ≠ 0 := by omega
  have h3 : ((k : ℤ) - j) ≠ 0 := by omega
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- The perturbed orientation is a quadratic polynomial in `ε`. -/
theorem orient_pert (a : IPoint) (i : ℕ) (b : IPoint) (j : ℕ) (c : IPoint) (k : ℕ) (ε : ℝ) :
    orient (pert a i ε) (pert b j ε) (pert c k ε) =
      (orientI a b c : ℝ) + (sosCoeff₁ a i b j c k : ℝ) * ε + (sosCoeff₂ i j k : ℝ) * ε ^ 2 := by
  simp only [pert, orient, cross, orientI, sosCoeff₁, sosCoeff₂, x_sub, y_sub, x_add, y_add,
    x_smul, y_smul, x_mk, y_mk, IPoint.x_toPoint2D, IPoint.y_toPoint2D]
  push_cast; ring

/-- The symbolically perturbed orientation: the sign of the first nonzero coefficient. -/
def orientSoS (a : IPoint) (i : ℕ) (b : IPoint) (j : ℕ) (c : IPoint) (k : ℕ) : ℤ :=
  if orientI a b c ≠ 0 then Int.sign (orientI a b c)
  else if sosCoeff₁ a i b j c k ≠ 0 then Int.sign (sosCoeff₁ a i b j c k)
  else Int.sign (sosCoeff₂ i j k)

/-- **No degeneracy survives.** -/
theorem orientSoS_ne_zero (a : IPoint) {i : ℕ} (b : IPoint) {j : ℕ} (c : IPoint) {k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : orientSoS a i b j c k ≠ 0 := by
  unfold orientSoS
  split_ifs with h0 h1
  · exact fun h => h0 (Int.sign_eq_zero_iff_zero.mp h)
  · exact fun h => h1 (Int.sign_eq_zero_iff_zero.mp h)
  · exact fun h => sosCoeff₂_ne_zero hij hik hjk (Int.sign_eq_zero_iff_zero.mp h)

/-- **Nondegenerate answers are unchanged.** -/
theorem orientSoS_of_ne_zero {a b c : IPoint} (h : orientI a b c ≠ 0) (i j k : ℕ) :
    orientSoS a i b j c k = Int.sign (orientI a b c) := by
  simp only [orientSoS, ne_eq, h, not_false_eq_true, ↓reduceIte]

/-- The sign of `c₀ + c₁ ε + c₂ ε²` for small `ε > 0` is that of the first nonzero coefficient. -/
theorem quad_sign_eventually (c₀ c₁ c₂ : ℝ) (h : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (0 < c₀ + c₁ * ε + c₂ * ε ^ 2 ↔
        (if c₀ ≠ 0 then 0 < c₀ else if c₁ ≠ 0 then 0 < c₁ else 0 < c₂)) ∧
      (c₀ + c₁ * ε + c₂ * ε ^ 2 < 0 ↔
        (if c₀ ≠ 0 then c₀ < 0 else if c₁ ≠ 0 then c₁ < 0 else c₂ < 0)) := by
  by_cases h0 : c₀ ≠ 0
  · refine ⟨min 1 (|c₀| / (|c₁| + |c₂| + 1)), lt_min one_pos (by positivity), fun ε hε hε₀ => ?_⟩
    simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
    have hε1 : ε < 1 := lt_of_lt_of_le hε₀ (min_le_left _ _)
    have hε2 : ε < |c₀| / (|c₁| + |c₂| + 1) := lt_of_lt_of_le hε₀ (min_le_right _ _)
    have hsmall : |c₁ * ε + c₂ * ε ^ 2| < |c₀| := by
      have hd : 0 < |c₁| + |c₂| + 1 := by positivity
      have h3 : (|c₁| + |c₂| + 1) * ε < |c₀| := by rwa [lt_div_iff₀ hd, mul_comm] at hε2
      calc |c₁ * ε + c₂ * ε ^ 2| ≤ |c₁ * ε| + |c₂ * ε ^ 2| := abs_add_le _ _
        _ = |c₁| * ε + |c₂| * ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (pow_pos hε 2)]
        _ ≤ |c₁| * ε + |c₂| * ε := by
          have : ε ^ 2 ≤ ε := by nlinarith
          nlinarith [abs_nonneg c₂]
        _ < |c₀| := by nlinarith [abs_nonneg c₁, abs_nonneg c₂]
    have hab := abs_lt.mp (lt_of_le_of_lt (le_refl _) hsmall)
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg] at hab
      constructor <;> constructor <;> intro _ <;> linarith [hab.1, hab.2]
    · rw [abs_of_pos hpos] at hab
      constructor <;> constructor <;> intro _ <;> linarith [hab.1, hab.2]
  · push Not at h0
    subst h0
    by_cases h1 : c₁ ≠ 0
    · refine ⟨|c₁| / (|c₂| + 1), by positivity, fun ε hε hε₀ => ?_⟩
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, h1, not_false_eq_true]
      have hd : 0 < |c₂| + 1 := by positivity
      have h3 : (|c₂| + 1) * ε < |c₁| := by rwa [lt_div_iff₀ hd, mul_comm] at hε₀
      have hsmall : |c₂ * ε| < |c₁| := by
        rw [abs_mul, abs_of_pos hε]; nlinarith [abs_nonneg c₂]
      have hab := abs_lt.mp hsmall
      have e : (0 : ℝ) + c₁ * ε + c₂ * ε ^ 2 = ε * (c₁ + c₂ * ε) := by ring
      rw [e]
      rcases lt_or_gt_of_ne h1 with hneg | hpos
      · rw [abs_of_neg hneg] at hab
        refine ⟨⟨fun hp => ?_, fun hp => absurd hp (not_lt.mpr hneg.le)⟩,
          ⟨fun _ => hneg, fun _ => mul_neg_of_pos_of_neg hε (by linarith)⟩⟩
        nlinarith
      · rw [abs_of_pos hpos] at hab
        refine ⟨⟨fun _ => hpos, fun _ => mul_pos hε (by linarith)⟩,
          ⟨fun hn => ?_, fun hn => absurd hn (not_lt.mpr hpos.le)⟩⟩
        nlinarith
    · push Not at h1
      subst h1
      have h2 : c₂ ≠ 0 := by rcases h with h | h | h <;> simp_all
      refine ⟨1, one_pos, fun ε hε _ => ?_⟩
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero, zero_add]
      have hε2 : 0 < ε ^ 2 := by positivity
      constructor
      · exact ⟨fun hp => by nlinarith, fun hp => mul_pos hp hε2⟩
      · exact ⟨fun hn => by nlinarith, fun hn => mul_neg_of_neg_of_pos hn hε2⟩

/-- **The limit semantics.** For distinct indices, `orientSoS` is the sign of the perturbed
orientation for every `ε` in some interval `(0, ε₀)`. -/
theorem orientSoS_spec (a : IPoint) {i : ℕ} (b : IPoint) {j : ℕ} (c : IPoint) {k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (0 < orient (pert a i ε) (pert b j ε) (pert c k ε) ↔ orientSoS a i b j c k = 1) ∧
      (orient (pert a i ε) (pert b j ε) (pert c k ε) < 0 ↔ orientSoS a i b j c k = -1) := by
  have h2 := sosCoeff₂_ne_zero hij hik hjk
  obtain ⟨ε₀, hε₀, hsign⟩ := quad_sign_eventually (orientI a b c : ℝ) (sosCoeff₁ a i b j c k : ℝ)
    (sosCoeff₂ i j k : ℝ) (Or.inr (Or.inr (by exact_mod_cast h2)))
  refine ⟨ε₀, hε₀, fun ε hε hlt => ?_⟩
  rw [orient_pert]
  obtain ⟨hp, hn⟩ := hsign ε hε hlt
  rw [hp, hn]
  unfold orientSoS
  have fin : ∀ x : ℤ, (0 < (x : ℝ) ↔ x.sign = 1) ∧ ((x : ℝ) < 0 ↔ x.sign = -1) := fun x => by
    rw [Int.sign_eq_one_iff_pos, Int.sign_eq_neg_one_iff_neg]
    exact ⟨by exact_mod_cast Iff.rfl, by exact_mod_cast Iff.rfl⟩
  by_cases h0 : orientI a b c = 0
  · by_cases h1 : sosCoeff₁ a i b j c k = 0
    · simp only [h0, h1, Int.cast_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      exact fin _
    · have h1r : (sosCoeff₁ a i b j c k : ℝ) ≠ 0 := by exact_mod_cast h1
      simp only [h0, h1r, h1, Int.cast_zero, ne_eq, not_true_eq_false, not_false_eq_true,
        ↓reduceIte]
      exact fin _
  · have h0r : (orientI a b c : ℝ) ≠ 0 := by exact_mod_cast h0
    simp only [h0, h0r, ne_eq, not_false_eq_true, ↓reduceIte]
    exact fin _

/-- Swapping the first two (point, index) pairs negates the answer. -/
theorem orientSoS_swap₁₂ (a : IPoint) (i : ℕ) (b : IPoint) (j : ℕ) (c : IPoint) (k : ℕ) :
    orientSoS b j a i c k = -orientSoS a i b j c k := by
  have e0 : orientI b a c = -orientI a b c := by unfold orientI; ring
  have e1 : sosCoeff₁ b j a i c k = -sosCoeff₁ a i b j c k := by unfold sosCoeff₁; ring
  have e2 : sosCoeff₂ j i k = -sosCoeff₂ i j k := by unfold sosCoeff₂; ring
  unfold orientSoS
  rw [e0, e1, e2]
  simp only [ne_eq, neg_eq_zero, Int.sign_neg]
  split_ifs <;> rfl

end ComputationalGeometry
