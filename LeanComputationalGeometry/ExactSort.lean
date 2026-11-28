import LeanComputationalGeometry.Exact
import Mathlib.Data.List.Perm.Basic

/-!
# Sorting integer points lexicographically

`msortI` is merge sort by the lexicographic order `lexLe`, written with structural recursion on a
fuel argument (the list length) so that the kernel can evaluate it, and `dedupAdj` removes adjacent
duplicates in one pass.

* `msortI_perm`, `pairwise_msortI`: the output is a permutation of the input, sorted;
* `mem_dedupAdj`, `pairwise_lexLt_dedupAdj`: on a sorted list, `dedupAdj` keeps the same points and
  leaves them strictly increasing;
* `sortedPts S = dedupAdj (msortI S)` therefore lists the points of `S` strictly increasing
  (`mem_sortedPts`, `pairwise_sortedPts`).

The comparison count of `msortI` is bounded in `ExactSortCost.lean`.
-/

namespace ComputationalGeometry

open List (Perm)

/-- Lexicographic order: by `x`, then by `y`. -/
def lexLe (a b : IPoint) : Bool := a.x < b.x || (a.x == b.x && a.y ≤ b.y)

theorem lexLe_total (a b : IPoint) : lexLe a b = true ∨ lexLe b a = true := by
  simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]; omega

theorem lexLe_trans {a b c : IPoint} (h₁ : lexLe a b = true) (h₂ : lexLe b c = true) :
    lexLe a c = true := by
  simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *; omega

theorem lexLe_antisymm {a b : IPoint} (h₁ : lexLe a b = true) (h₂ : lexLe b a = true) : a = b := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    IPoint.mk.injEq] at *
  omega

/-! ## Merge sort -/

/-- Merge two lists, with fuel. -/
def mergeF : ℕ → List IPoint → List IPoint → List IPoint
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    if lexLe x y then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

/-- Merge two lists. -/
def mergeI (xs ys : List IPoint) : List IPoint := mergeF (xs.length + ys.length) xs ys

/-- Merge sort, with fuel. -/
def msortF : ℕ → List IPoint → List IPoint
  | 0, l => l
  | f + 1, l =>
    if l.length ≤ 1 then l
    else mergeI (msortF f (l.take (l.length / 2))) (msortF f (l.drop (l.length / 2)))

/-- Merge sort by `lexLe`. -/
def msortI (l : List IPoint) : List IPoint := msortF l.length l

theorem mergeF_perm : ∀ (f : ℕ) (xs ys : List IPoint), Perm (mergeF f xs ys) (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => List.Perm.refl _
  | _ + 1, _ :: _, [] => by simp [mergeF]
  | f + 1, x :: xs, y :: ys => by
    simp only [mergeF]
    split_ifs
    · exact (mergeF_perm f xs (y :: ys)).cons x
    · exact ((mergeF_perm f (x :: xs) ys).cons y).trans List.perm_middle.symm

theorem pairwise_mergeF : ∀ (f : ℕ) (xs ys : List IPoint), xs.length + ys.length ≤ f →
    xs.Pairwise (fun a b => lexLe a b = true) → ys.Pairwise (fun a b => lexLe a b = true) →
    (mergeF f xs ys).Pairwise (fun a b => lexLe a b = true)
  | 0, xs, ys, hf, hx, hy => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simpa [mergeF] using hy
  | _ + 1, [], _, _, _, hy => hy
  | _ + 1, _ :: _, [], _, hx, _ => hx
  | f + 1, x :: xs, y :: ys, hf, hx, hy => by
    simp only [mergeF]
    split_ifs with hxy
    · refine List.Pairwise.cons (fun z hz => ?_) (pairwise_mergeF f xs (y :: ys) (by simp at hf ⊢; omega)
        hx.of_cons hy)
      rcases List.mem_append.mp ((mergeF_perm f xs (y :: ys)).subset hz) with hz | hz
      · exact List.rel_of_pairwise_cons hx hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact lexLe_trans hxy (List.rel_of_pairwise_cons hy hz)
    · have hyx : lexLe y x = true := (lexLe_total x y).resolve_left hxy
      refine List.Pairwise.cons (fun z hz => ?_) (pairwise_mergeF f (x :: xs) ys
        (by simp at hf ⊢; omega) hx hy.of_cons)
      rcases List.mem_append.mp ((mergeF_perm f (x :: xs) ys).subset hz) with hz | hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hyx
        · exact lexLe_trans hyx (List.rel_of_pairwise_cons hx hz)
      · exact List.rel_of_pairwise_cons hy hz

theorem mergeI_perm (xs ys : List IPoint) : Perm (mergeI xs ys) (xs ++ ys) := mergeF_perm _ _ _

theorem pairwise_mergeI {xs ys : List IPoint} (hx : xs.Pairwise (fun a b => lexLe a b = true))
    (hy : ys.Pairwise (fun a b => lexLe a b = true)) :
    (mergeI xs ys).Pairwise (fun a b => lexLe a b = true) :=
  pairwise_mergeF _ _ _ le_rfl hx hy

theorem msortF_perm : ∀ (f : ℕ) (l : List IPoint), Perm (msortF f l) l
  | 0, _ => List.Perm.refl _
  | f + 1, l => by
    simp only [msortF]
    split_ifs
    · exact List.Perm.refl _
    · refine (mergeI_perm _ _).trans ?_
      refine ((msortF_perm f _).append (msortF_perm f _)).trans ?_
      rw [List.take_append_drop]

theorem pairwise_msortF : ∀ (f : ℕ) (l : List IPoint), l.length ≤ f →
    (msortF f l).Pairwise (fun a b => lexLe a b = true)
  | 0, l, hf => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msortF]
  | f + 1, l, hf => by
    simp only [msortF]
    split_ifs with h1
    · match l, h1 with
      | [], _ => exact List.Pairwise.nil
      | [_], _ => exact List.pairwise_singleton _ _
    · exact pairwise_mergeI (pairwise_msortF f _ (by simp; omega))
        (pairwise_msortF f _ (by simp; omega))

theorem msortI_perm (l : List IPoint) : Perm (msortI l) l := msortF_perm _ _

theorem pairwise_msortI (l : List IPoint) : (msortI l).Pairwise (fun a b => lexLe a b = true) :=
  pairwise_msortF _ _ le_rfl

/-! ## Removing adjacent duplicates -/

/-- Remove adjacent duplicates: on a sorted list, every duplicate; one pass. -/
def dedupAdj : List IPoint → List IPoint
  | a :: b :: rest => if a = b then dedupAdj (b :: rest) else a :: dedupAdj (b :: rest)
  | l => l

theorem mem_dedupAdj : ∀ (l : List IPoint) (x : IPoint), x ∈ dedupAdj l ↔ x ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: rest, x => by
    simp only [dedupAdj]
    split_ifs with hab
    · rw [mem_dedupAdj (b :: rest) x]; subst hab; simp
    · rw [List.mem_cons, mem_dedupAdj (b :: rest) x]; simp

/-- On a sorted list, `dedupAdj` leaves the points strictly increasing: sorted and without
duplicates. -/
theorem pairwise_ne_dedupAdj : ∀ l : List IPoint, l.Pairwise (fun a b => lexLe a b = true) →
    (dedupAdj l).Pairwise (fun a b => lexLe a b = true ∧ a ≠ b)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    have ih := pairwise_ne_dedupAdj (b :: rest) h.of_cons
    simp only [dedupAdj]
    split_ifs with hab
    · exact ih
    · refine List.Pairwise.cons (fun y hy => ?_) ih
      have hy' := (mem_dedupAdj (b :: rest) y).mp hy
      have hay : lexLe a y = true := List.rel_of_pairwise_cons h hy'
      refine ⟨hay, fun hay' => ?_⟩
      subst hay'
      rcases List.mem_cons.mp hy' with rfl | hy''
      · exact hab rfl
      · exact hab (lexLe_antisymm (List.rel_of_pairwise_cons h (List.mem_cons_self ..))
          (List.rel_of_pairwise_cons h.of_cons hy''))

/-- The points of `S`, sorted lexicographically, without duplicates. -/
def sortedPts (S : List IPoint) : List IPoint := dedupAdj (msortI S)

theorem mem_sortedPts (S : List IPoint) (x : IPoint) : x ∈ sortedPts S ↔ x ∈ S := by
  rw [sortedPts, mem_dedupAdj]; exact (msortI_perm S).mem_iff

theorem pairwise_sortedPts (S : List IPoint) :
    (sortedPts S).Pairwise (fun a b => lexLe a b = true ∧ a ≠ b) :=
  pairwise_ne_dedupAdj _ (pairwise_msortI S)

end ComputationalGeometry
