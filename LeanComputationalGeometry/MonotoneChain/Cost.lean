import LeanComputationalGeometry.MonotoneChain.Complete
import Mathlib.Data.Nat.Log

/-!
# The cost of the monotone chain

**Cost model.** The cost of an algorithm is the number of primitive comparisons it makes: a
lexicographic comparison `lexLe` in merge sort, an equality test of two points in `dedupAdj`, an
orientation test `orientI a b p ≤ 0` in `popPush`. Each is unit cost (the RAM model with integer
operations at unit cost; bit complexity is not modelled). List traversal, allocation and index
arithmetic are not counted. Each cost function follows the recursion of the function it counts,
branch for branch.

* `msortCost_le`: merge sort makes at most `n ⌈log₂ n⌉` comparisons;
* `dedupCost_le`: removing adjacent duplicates makes at most `n` tests;
* `chainCost_le`: building one chain makes at most `2 n` orientation tests (each point is
  pushed once and popped at most once: `popPushCost_add_length`);
* `monotoneChainCost_le`: the monotone chain makes at most `n ⌈log₂ n⌉ + 5 n` comparisons.

The run-time check of `convexHullI` (`checkHullI`) is not part of this bound: it tests every input
point against every hull edge, `O(n h)` orientation tests for a hull of `h` vertices. Since
`convexHullI S = some (monotoneChainI S)` (`convexHullI_eq`), `monotoneChainI` is the check-free
API, with the bound below.
-/

namespace ComputationalGeometry

/-! ## Merge sort -/

/-- Comparisons made by `mergeF`. -/
def mergeCostF : ℕ → List IPoint → List IPoint → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _ :: _, [] => 0
  | f + 1, x :: xs, y :: ys =>
    1 + if lexLe x y then mergeCostF f xs (y :: ys) else mergeCostF f (x :: xs) ys

theorem mergeCostF_le : ∀ (f : ℕ) (xs ys : List IPoint), mergeCostF f xs ys ≤ xs.length + ys.length
  | 0, _, _ => Nat.zero_le _
  | _ + 1, [], _ => Nat.zero_le _
  | _ + 1, _ :: _, [] => Nat.zero_le _
  | f + 1, x :: xs, y :: ys => by
    simp only [mergeCostF]
    split_ifs
    · have := mergeCostF_le f xs (y :: ys); simp at this ⊢; omega
    · have := mergeCostF_le f (x :: xs) ys; simp at this ⊢; omega

/-- Comparisons made by `msortF`. -/
def msortCostF : ℕ → List IPoint → ℕ
  | 0, _ => 0
  | f + 1, l =>
    if l.length ≤ 1 then 0
    else msortCostF f (l.take (l.length / 2)) + msortCostF f (l.drop (l.length / 2)) +
      mergeCostF ((msortF f (l.take (l.length / 2))).length +
        (msortF f (l.drop (l.length / 2))).length)
        (msortF f (l.take (l.length / 2))) (msortF f (l.drop (l.length / 2)))

/-- Comparisons made by `msortI`. -/
def msortCost (l : List IPoint) : ℕ := msortCostF l.length l

theorem msortCostF_le : ∀ (f : ℕ) (l : List IPoint), l.length ≤ f →
    msortCostF f l ≤ l.length * Nat.clog 2 l.length
  | 0, l, _ => by simp [msortCostF]
  | f + 1, l, hf => by
    simp only [msortCostF]
    split_ifs with h1
    · exact Nat.zero_le _
    · set n := l.length with hn
      have hn2 : 2 ≤ n := by omega
      have htake : (l.take (n / 2)).length = n / 2 := by simp; omega
      have hdrop : (l.drop (n / 2)).length = n - n / 2 := by simp only [List.length_drop, ← hn]
      have ih1 := msortCostF_le f (l.take (n / 2)) (by omega)
      have ih2 := msortCostF_le f (l.drop (n / 2)) (by omega)
      have hm : mergeCostF ((msortF f (l.take (n / 2))).length +
          (msortF f (l.drop (n / 2))).length) (msortF f (l.take (n / 2)))
          (msortF f (l.drop (n / 2))) ≤ n := by
        calc _ ≤ (msortF f (l.take (n / 2))).length + (msortF f (l.drop (n / 2))).length :=
              mergeCostF_le _ _ _
          _ = n := by rw [(msortF_perm f _).length_eq, (msortF_perm f _).length_eq, htake, hdrop]; omega
      rw [htake] at ih1
      rw [hdrop] at ih2
      -- `⌈log₂ ⌈n/2⌉⌉ = ⌈log₂ n⌉ - 1`, and `⌊n/2⌋ ≤ ⌈n/2⌉`
      have hc : Nat.clog 2 n = Nat.clog 2 ((n + 2 - 1) / 2) + 1 := Nat.clog_of_two_le (by norm_num) hn2
      have hceil : (n + 2 - 1) / 2 = n - n / 2 := by omega
      rw [hceil] at hc
      have hmono : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) := Nat.clog_mono_right 2 (by omega)
      set c := Nat.clog 2 (n - n / 2)
      have e1 : n / 2 * Nat.clog 2 (n / 2) ≤ n / 2 * c := Nat.mul_le_mul_left _ hmono
      have hab : n / 2 + (n - n / 2) = n := by omega
      have e2 : n * Nat.clog 2 n = n / 2 * c + (n - n / 2) * c + n := by
        rw [hc]
        nth_rewrite 1 [← hab]
        ring_nf
        omega
      omega

/-- **Merge sort makes at most `n ⌈log₂ n⌉` comparisons.** -/
theorem msortCost_le (l : List IPoint) : msortCost l ≤ l.length * Nat.clog 2 l.length :=
  msortCostF_le _ _ le_rfl

/-! ## Removing duplicates -/

/-- Equality tests made by `dedupAdj`. -/
def dedupCost : List IPoint → ℕ
  | _ :: b :: rest => 1 + dedupCost (b :: rest)
  | _ => 0

theorem dedupCost_le : ∀ l : List IPoint, dedupCost l ≤ l.length
  | [] => Nat.zero_le _
  | [_] => Nat.zero_le _
  | _ :: b :: rest => by
    have := dedupCost_le (b :: rest); simp only [dedupCost, List.length_cons] at this ⊢; omega

theorem length_dedupAdj_le : ∀ l : List IPoint, (dedupAdj l).length ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => by
    have := length_dedupAdj_le (b :: rest)
    simp only [dedupAdj]
    split_ifs <;> simp only [List.length_cons] at this ⊢ <;> omega

/-! ## One chain -/

/-- Orientation tests made by `popPush`. -/
def popPushCost : List IPoint → IPoint → ℕ
  | b :: a :: rest, p => 1 + if orientI a b p ≤ 0 then popPushCost (a :: rest) p else 0
  | _, _ => 0

/-- Each test either pops a point or ends the push: cost plus new height is at most old height
plus `2`. -/
theorem popPushCost_add_length :
    ∀ (st : List IPoint) (p : IPoint), popPushCost st p + (popPush st p).length ≤ st.length + 2
  | [], _ => by simp [popPushCost, popPush]
  | [_], _ => by simp [popPushCost, popPush]
  | b :: a :: rest, p => by
    simp only [popPushCost, popPush]
    split_ifs
    · have := popPushCost_add_length (a :: rest) p; simp only [List.length_cons] at this ⊢; omega
    · simp only [List.length_cons]; omega

/-- Orientation tests made by pushing `ps` on the stack `st`. -/
def chainCostAux : List IPoint → List IPoint → ℕ
  | _, [] => 0
  | st, p :: ps => popPushCost st p + chainCostAux (popPush st p) ps

theorem chainCostAux_add_length : ∀ (ps st : List IPoint),
    chainCostAux st ps + (ps.foldl popPush st).length ≤ st.length + 2 * ps.length
  | [], st => by simp [chainCostAux]
  | p :: ps, st => by
    have h1 := popPushCost_add_length st p
    have h2 := chainCostAux_add_length ps (popPush st p)
    simp only [chainCostAux, List.foldl_cons, List.length_cons]
    omega

/-- Orientation tests made by `halfChainI`. -/
def chainCost (ps : List IPoint) : ℕ := chainCostAux [] ps

/-- **One chain makes at most `2 n` orientation tests.** -/
theorem chainCost_le (ps : List IPoint) : chainCost ps ≤ 2 * ps.length := by
  have := chainCostAux_add_length ps []
  simp only [List.length_nil] at this
  unfold chainCost; omega

/-! ## The whole algorithm -/

/-- Comparisons made by `monotoneChainI`: sorting, removing duplicates, and the two chains. -/
def monotoneChainCost (S : List IPoint) : ℕ :=
  msortCost S + dedupCost (msortI S) + chainCost (sortedPts S) + chainCost (sortedPts S).reverse

/-- **The monotone chain makes at most `n ⌈log₂ n⌉ + 5 n` comparisons** on `n` input points. -/
theorem monotoneChainCost_le (S : List IPoint) :
    monotoneChainCost S ≤ S.length * Nat.clog 2 S.length + 5 * S.length := by
  have h1 := msortCost_le S
  have hlen : (msortI S).length = S.length := (msortI_perm S).length_eq
  have h2 := dedupCost_le (msortI S)
  have h3 : (sortedPts S).length ≤ S.length := by
    have := length_dedupAdj_le (msortI S); unfold sortedPts; omega
  have h4 := chainCost_le (sortedPts S)
  have h5 := chainCost_le (sortedPts S).reverse
  rw [List.length_reverse] at h5
  unfold monotoneChainCost
  omega

end ComputationalGeometry
