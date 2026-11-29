import LeanComputationalGeometry.Orientation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic

/-!
# Small ears of a closed polygon, from its L1 perimeter

For a closed polygon `v₀, …, v_{n-1}` (indices mod `n`) with L1 perimeter at
most `L`, some ear `v_i v_{i+1} v_{i+2}` has area at most `L² / (2 n²)`
(`exists_small_ear`). No convexity is assumed.

- `abs_cross_le_l1`: `|u_x v_y − u_y v_x| ≤ ‖u‖₁ ‖v‖₁`.
- Averaging over the `n` consecutive pairs of edges, whose L1 lengths add up
  to twice the perimeter, and AM–GM give the bound.

For a convex polygon in the unit square the L1 perimeter is at most 4, which
would give an ear of area at most `8/n²`; that perimeter bound needs the
unimodality of each coordinate along a convex polygon and is not proved here
(see `docs/EXTREMAL_ROADMAP.md`). Numerically the smallest ear of a convex
`n`-gon in the unit square is at most `0.6 · 8/n²` for `n = 5, …, 16`.
-/

namespace ComputationalGeometry

open Point2D Finset

/-- The L1 length of a vector. -/
def l1 (u : Point2D) : ℝ := |u.x| + |u.y|

theorem l1_nonneg (u : Point2D) : 0 ≤ l1 u := by unfold l1; positivity

theorem abs_cross_le_l1 (u v : Point2D) : |cross u v| ≤ l1 u * l1 v := by
  unfold cross l1
  calc |u.x * v.y - u.y * v.x| ≤ |u.x * v.y| + |u.y * v.x| := abs_sub _ _
    _ = |u.x| * |v.y| + |u.y| * |v.x| := by rw [abs_mul, abs_mul]
    _ ≤ (|u.x| + |u.y|) * (|v.x| + |v.y|) := by
        nlinarith [abs_nonneg u.x, abs_nonneg u.y, abs_nonneg v.x, abs_nonneg v.y]

/-- **A small ear.** A closed polygon with `n ≥ 1` vertices and L1 perimeter at
most `L` has three consecutive vertices spanning area at most `L² / (2 n²)`. -/
theorem exists_small_ear {n : ℕ} [NeZero n] (v : Fin n → Point2D) {L : ℝ}
    (hL : ∑ i, l1 (v (i + 1) - v i) ≤ L) :
    ∃ i : Fin n, |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ L ^ 2 / (2 * n ^ 2) := by
  set ℓ : Fin n → ℝ := fun i => l1 (v (i + 1) - v i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- the pair sums add up to twice the perimeter
  have hsum : ∑ i, (ℓ i + ℓ (i + 1)) ≤ 2 * L := by
    rw [sum_add_distrib]
    have : ∑ i, ℓ (i + 1) = ∑ i, ℓ i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [this]; linarith
  -- some pair sum is at most the average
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
    rw [hcross]; exact abs_cross_le_l1 _ _
  have h2 : ℓ i * ℓ (i + 1) ≤ ((ℓ i + ℓ (i + 1)) / 2) ^ 2 := by
    nlinarith [sq_nonneg (ℓ i - ℓ (i + 1))]
  have hpos : 0 ≤ ℓ i + ℓ (i + 1) := add_nonneg (l1_nonneg _) (l1_nonneg _)
  have h3 : ((ℓ i + ℓ (i + 1)) / 2) ^ 2 ≤ (L / n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ two_pos]
    calc ℓ i + ℓ (i + 1) ≤ 2 * L / n := hi
      _ = L / n * 2 := by ring
  calc |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ (L / n) ^ 2 / 2 := by linarith
    _ = L ^ 2 / (2 * n ^ 2) := by field_simp

end ComputationalGeometry
