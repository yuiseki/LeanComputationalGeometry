import LeanComputationalGeometry.MonotoneChain.Stack

/-!
# Consecutive pairs and triples of a list

`AllEdges f l` says `f` holds for every pair of consecutive entries of `l`, `AllTriples g l` for
every triple. They glue along a shared entry (`AllEdges.glue`, `AllTriples.glue`), and the
cyclic checks of `checkHullI` are windows of the closed ring:

* `leftOfAllI_of_allEdges`: `leftOfAllI H p` holds when `p` is on the left of every edge of
  `H ++ [H.head]`;
* `turnsLeftI_of_allTriples`: `turnsLeftI H` holds when every triple of
  `H.getLast :: H ++ [H.head]` turns strictly left.

A stack read bottom-up is its reverse, and `allEdges_reverse`, `allTriples_reverse` turn the
stack predicates of `Stack.lean` into these.
-/

namespace ComputationalGeometry

/-- `f` holds for every pair of consecutive entries. -/
def AllEdges (f : IPoint → IPoint → Prop) : List IPoint → Prop
  | a :: b :: rest => f a b ∧ AllEdges f (b :: rest)
  | _ => True

/-- `g` holds for every triple of consecutive entries. -/
def AllTriples (g : IPoint → IPoint → IPoint → Prop) : List IPoint → Prop
  | a :: b :: c :: rest => g a b c ∧ AllTriples g (b :: c :: rest)
  | _ => True

theorem allEdges_iff (f : IPoint → IPoint → Prop) :
    ∀ l : List IPoint, AllEdges f l ↔ ∀ i (h : i + 1 < l.length), f l[i] l[i + 1]
  | [] => by simp [AllEdges]
  | [a] => by simp [AllEdges]
  | a :: b :: rest => by
    rw [AllEdges, allEdges_iff f (b :: rest)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · exact h0
      · exact h i (by simp at hi ⊢; omega)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simp at hi ⊢; omega)⟩

theorem allTriples_iff (g : IPoint → IPoint → IPoint → Prop) :
    ∀ l : List IPoint, AllTriples g l ↔ ∀ i (h : i + 2 < l.length), g l[i] l[i + 1] l[i + 2]
  | [] => by simp [AllTriples]
  | [a] => by simp [AllTriples]
  | [a, b] => by simp [AllTriples]
  | a :: b :: c :: rest => by
    rw [AllTriples, allTriples_iff g (b :: c :: rest)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · exact h0
      · exact h i (by simp at hi ⊢; omega)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simp at hi ⊢; omega)⟩

/-- Edges glue along a shared entry. -/
theorem AllEdges.glue {f : IPoint → IPoint → Prop} :
    ∀ (A : List IPoint) {x : IPoint} {B : List IPoint}, AllEdges f (A ++ [x]) →
      AllEdges f (x :: B) → AllEdges f (A ++ x :: B)
  | [], _, _, _, h => h
  | [_], _, _, h₁, h₂ => ⟨h₁.1, h₂⟩
  | _ :: a' :: A, _, _, h₁, h₂ => ⟨h₁.1, AllEdges.glue (a' :: A) h₁.2 h₂⟩

/-- Triples glue along a shared entry, given the triple through it. -/
theorem AllTriples.glue {g : IPoint → IPoint → IPoint → Prop} :
    ∀ (A : List IPoint) {a x b : IPoint} {B : List IPoint}, AllTriples g (A ++ [a, x]) →
      AllTriples g (x :: b :: B) → g a x b → AllTriples g (A ++ a :: x :: b :: B)
  | [], _, _, _, _, _, h₂, hj => ⟨hj, h₂⟩
  | [c], _, _, _, _, h₁, h₂, hj => ⟨h₁.1, hj, h₂⟩
  | c :: c' :: A, _, _, _, _, h₁, h₂, hj => by
    cases A with
    | nil => exact ⟨h₁.1, AllTriples.glue [c'] h₁.2 h₂ hj⟩
    | cons d A' => exact ⟨h₁.1, AllTriples.glue (c' :: d :: A') h₁.2 h₂ hj⟩

theorem allEdges_reverse (f : IPoint → IPoint → Prop) (l : List IPoint) :
    AllEdges f l.reverse ↔ AllEdges (fun a b => f b a) l := by
  rw [allEdges_iff, allEdges_iff]
  constructor
  · intro h i hi
    have := h (l.length - 2 - i) (by simp; omega)
    simp only [List.getElem_reverse] at this
    convert this using 2 <;> (try simp only [List.length_reverse] at *) <;> omega
  · intro h i hi
    simp only [List.length_reverse] at hi
    have := h (l.length - 2 - i) (by omega)
    simp only [List.getElem_reverse]
    convert this using 2 <;> (try simp only [List.length_reverse] at *) <;> omega

theorem allTriples_reverse (g : IPoint → IPoint → IPoint → Prop) (l : List IPoint) :
    AllTriples g l.reverse ↔ AllTriples (fun a b c => g c b a) l := by
  rw [allTriples_iff, allTriples_iff]
  constructor
  · intro h i hi
    have := h (l.length - 3 - i) (by simp; omega)
    simp only [List.getElem_reverse] at this
    convert this using 2 <;> (try simp only [List.length_reverse] at *) <;> omega
  · intro h i hi
    simp only [List.length_reverse] at hi
    have := h (l.length - 3 - i) (by omega)
    simp only [List.getElem_reverse]
    convert this using 2 <;> (try simp only [List.length_reverse] at *) <;> omega

/-- The stack predicates, read bottom-up. -/
theorem stackEdges_iff (Q : IPoint → Prop) :
    ∀ st : List IPoint, StackEdges Q st ↔ AllEdges (fun b a => ∀ q, Q q → 0 ≤ orientI a b q) st
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | b :: a :: rest => by rw [StackEdges, AllEdges, stackEdges_iff Q (a :: rest)]

theorem stackTurns_iff :
    ∀ st : List IPoint, StackTurns st ↔ AllTriples (fun c b a => 0 < orientI a b c) st
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | [_, _] => Iff.rfl
  | c :: b :: a :: rest => by rw [StackTurns, AllTriples, stackTurns_iff (b :: a :: rest)]

theorem stackDesc_iff :
    ∀ st : List IPoint, StackDesc st ↔ AllEdges (fun b a => lexLt a b) st
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | b :: a :: rest => by rw [StackDesc, AllEdges, stackDesc_iff (a :: rest)]

/-! ## The cyclic checks as windows -/

theorem leftOfAllI_of_allEdges {H : List IPoint} (hne : H ≠ []) {p : IPoint}
    (h : AllEdges (fun a b => 0 ≤ orientI a b p) (H ++ [H.head hne])) : leftOfAllI H p = true := by
  rw [allEdges_iff] at h
  simp only [leftOfAllI, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have hpos := List.length_pos_of_ne_nil hne
  have := h i (by simp; omega)
  have e1 : (H ++ [H.head hne])[i]'(by simp; omega) = getPt H i := by
    rw [getPt_eq H hi, List.getElem_append_left hi]
  have e2 : (H ++ [H.head hne])[i + 1]'(by simp; omega) = getPt H (nextIdx H.length i) := by
    simp only [nextIdx, beq_iff_eq]
    split_ifs with hl
    · rw [getPt_eq H hpos, List.getElem_append_right (by omega)]
      simp [hl, List.head_eq_getElem]
    · rw [getPt_eq H (by omega), List.getElem_append_left (by omega)]
  rwa [e1, e2] at this

theorem turnsLeftI_of_allTriples {H : List IPoint} (hne : H ≠ [])
    (h : AllTriples (fun a b c => 0 < orientI a b c) (H.getLast hne :: (H ++ [H.head hne]))) :
    turnsLeftI H = true := by
  rw [allTriples_iff] at h
  simp only [turnsLeftI, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have hpos := List.length_pos_of_ne_nil hne
  have := h i (by simp; omega)
  have e1 : (H.getLast hne :: (H ++ [H.head hne]))[i]'(by simp; omega) =
      getPt H (prevIdx H.length i) := by
    simp only [prevIdx, beq_iff_eq]
    split_ifs with h0
    · subst h0
      rw [getPt_eq H (by omega)]
      simp [List.getLast_eq_getElem]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [getPt_eq H (by omega), List.getElem_cons_succ, List.getElem_append_left (by omega)]
      congr 1
  have e2 : (H.getLast hne :: (H ++ [H.head hne]))[i + 1]'(by simp; omega) = getPt H i := by
    rw [getPt_eq H hi, List.getElem_cons_succ, List.getElem_append_left hi]
  have e3 : (H.getLast hne :: (H ++ [H.head hne]))[i + 2]'(by simp; omega) =
      getPt H (nextIdx H.length i) := by
    simp only [nextIdx, beq_iff_eq]
    split_ifs with hl
    · rw [getPt_eq H hpos, List.getElem_cons_succ, List.getElem_append_right (by omega)]
      simp [hl, List.head_eq_getElem]
    · rw [getPt_eq H (by omega), List.getElem_cons_succ, List.getElem_append_left (by omega)]
  rwa [e1, e2, e3] at this

end ComputationalGeometry
