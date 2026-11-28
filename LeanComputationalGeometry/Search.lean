import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

/-!
# One-dimensional searching

Binary search for the first position not below a key (`lowerBound`), on a sequence given as a
function `a : ℕ → ℤ` read on the window `[lo, lo + len)`, and its use for one-dimensional range
counting (`rangeCount`).

**Cost model.** The cost of a search is the number of key comparisons `a mid < x` it makes
(`lowerBoundCost`, defined by the same recursion as the search). Arithmetic on indices is not
counted, and comparisons are unit cost (the model of comparison-based searching; it says nothing
about the bit length of the keys).

* `lowerBound_spec`: on a nondecreasing window, `lowerBound` returns the position `r` with every
  entry before it `< x` and every entry from it on `≥ x`;
* `lowerBoundCost_le`: at most `⌊log₂ len⌋ + 1` comparisons;
* `rangeCount_eq_card`: the number of entries in `[x₁, x₂]` is the difference of two searches,
  so a range count costs at most `2 (⌊log₂ n⌋ + 1)` comparisons (`rangeCountCost_le`).
-/

namespace ComputationalGeometry

/-- The first position in `[lo, lo + len)` whose entry is not below `x` (or `lo + len`). -/
def lowerBound (a : ℕ → ℤ) (x : ℤ) (lo len : ℕ) : ℕ :=
  if h : len = 0 then lo
  else
    let half := len / 2
    if a (lo + half) < x then lowerBound a x (lo + half + 1) (len - half - 1)
    else lowerBound a x lo half
termination_by len
decreasing_by all_goals omega

/-- The number of comparisons `lowerBound` makes. -/
def lowerBoundCost (a : ℕ → ℤ) (x : ℤ) (lo len : ℕ) : ℕ :=
  if h : len = 0 then 0
  else
    let half := len / 2
    1 + if a (lo + half) < x then lowerBoundCost a x (lo + half + 1) (len - half - 1)
      else lowerBoundCost a x lo half
termination_by len
decreasing_by all_goals omega

/-- `a` is nondecreasing on `[lo, hi)`. -/
def MonotoneOn' (a : ℕ → ℤ) (lo hi : ℕ) : Prop := ∀ i j, lo ≤ i → i ≤ j → j < hi → a i ≤ a j

/-- **Correctness of binary search.** -/
theorem lowerBound_spec (a : ℕ → ℤ) (x : ℤ) :
    ∀ len lo, MonotoneOn' a lo (lo + len) →
      lo ≤ lowerBound a x lo len ∧ lowerBound a x lo len ≤ lo + len ∧
      (∀ i, lo ≤ i → i < lowerBound a x lo len → a i < x) ∧
      (∀ i, lowerBound a x lo len ≤ i → i < lo + len → x ≤ a i) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo hmono
    by_cases h0 : len = 0
    · subst h0; rw [lowerBound]; simp only [↓reduceDIte]
      exact ⟨le_rfl, by omega, fun i h1 h2 => by omega, fun i h1 h2 => by omega⟩
    rw [lowerBound]; simp only [h0, ↓reduceDIte]
    set half := len / 2 with hhalf
    by_cases hlt : a (lo + half) < x
    · -- the middle entry is below `x`: go right
      simp only [hlt, ↓reduceIte]
      have hm : MonotoneOn' a (lo + half + 1) (lo + half + 1 + (len - half - 1)) :=
        fun i j hi hij hj => hmono i j (by omega) hij (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := ih (len - half - 1) (by omega) (lo + half + 1) hm
      refine ⟨by omega, by omega, fun i hi1 hi2 => ?_, fun i hi1 hi2 => h4 i hi1 (by omega)⟩
      by_cases hi : i ≤ lo + half
      · exact lt_of_le_of_lt (hmono i (lo + half) hi1 hi (by omega)) hlt
      · exact h3 i (by omega) hi2
    · -- the middle entry is not below `x`: go left
      simp only [hlt, ↓reduceIte]
      have hm : MonotoneOn' a lo (lo + half) := fun i j hi hij hj => hmono i j hi hij (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := ih half (by omega) lo hm
      refine ⟨h1, by omega, h3, fun i hi1 hi2 => ?_⟩
      by_cases hi : i < lo + half
      · exact h4 i hi1 hi
      · exact le_trans (not_lt.mp hlt) (hmono (lo + half) i (by omega) (by omega) hi2)

/-- **Cost of binary search**: at most `⌊log₂ len⌋ + 1` comparisons. -/
theorem lowerBoundCost_le (a : ℕ → ℤ) (x : ℤ) :
    ∀ len lo, lowerBoundCost a x lo len ≤ Nat.log 2 len + 1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo
    by_cases h0 : len = 0
    · subst h0; rw [lowerBoundCost]; simp only [↓reduceDIte]; omega
    rw [lowerBoundCost]; simp only [h0, ↓reduceDIte]
    have key : ∀ m, m ≤ len / 2 → m < len →
        (∀ lo', lowerBoundCost a x lo' m ≤ Nat.log 2 m + 1) →
        ∀ lo', 1 + lowerBoundCost a x lo' m ≤ Nat.log 2 len + 1 := by
      intro m hm hml hcost lo'
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [lowerBoundCost]; simp only [↓reduceDIte]; omega
      · have hlen2 : 2 ≤ len := by omega
        have h1 : Nat.log 2 m ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hm
        have h2 : Nat.log 2 (len / 2) = Nat.log 2 len - 1 := Nat.log_div_base 2 len
        have h3 : 1 ≤ Nat.log 2 len :=
          Nat.le_log_of_pow_le Nat.one_lt_two (by rw [pow_one]; exact hlen2)
        have := hcost lo'
        omega
    split_ifs
    · exact key _ (by omega) (by omega) (ih _ (by omega)) _
    · exact key _ le_rfl (by omega) (ih _ (by omega)) _

/-! ## One-dimensional range counting -/

/-- The number of entries of `a` on `[0, n)` with value in `[x₁, x₂]`, by two binary searches. -/
def rangeCount (a : ℕ → ℤ) (n : ℕ) (x₁ x₂ : ℤ) : ℕ :=
  lowerBound a (x₂ + 1) 0 n - lowerBound a x₁ 0 n

/-- Its cost: the comparisons of the two searches. -/
def rangeCountCost (a : ℕ → ℤ) (n : ℕ) (x₁ x₂ : ℤ) : ℕ :=
  lowerBoundCost a (x₂ + 1) 0 n + lowerBoundCost a x₁ 0 n

/-- **Range counting.** On a nondecreasing sequence, `rangeCount` counts the entries in
`[x₁, x₂]`. -/
theorem rangeCount_eq_card {a : ℕ → ℤ} {n : ℕ} (hmono : MonotoneOn' a 0 n) (x₁ x₂ : ℤ) :
    rangeCount a n x₁ x₂ = ((Finset.range n).filter fun i => x₁ ≤ a i ∧ a i ≤ x₂).card := by
  obtain ⟨-, hr₁, hlt₁, hge₁⟩ := lowerBound_spec a x₁ n 0 (by simpa using hmono)
  obtain ⟨-, hr₂, hlt₂, hge₂⟩ := lowerBound_spec a (x₂ + 1) n 0 (by simpa using hmono)
  set r₁ := lowerBound a x₁ 0 n
  set r₂ := lowerBound a (x₂ + 1) 0 n
  have hset : ((Finset.range n).filter fun i => x₁ ≤ a i ∧ a i ≤ x₂) = Finset.Ico r₁ r₂ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hc; have := hlt₁ i (by omega) (by omega); omega
      · by_contra hc; have := hge₂ i (by omega) (by omega); omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, hge₁ i h1 (by omega), ?_⟩
      have := hlt₂ i (by omega) h2; omega
  rw [hset, Nat.card_Ico]
  rfl

theorem rangeCountCost_le (a : ℕ → ℤ) (n : ℕ) (x₁ x₂ : ℤ) :
    rangeCountCost a n x₁ x₂ ≤ 2 * (Nat.log 2 n + 1) := by
  have h1 := lowerBoundCost_le a (x₂ + 1) n 0
  have h2 := lowerBoundCost_le a x₁ n 0
  unfold rangeCountCost; omega

end ComputationalGeometry
