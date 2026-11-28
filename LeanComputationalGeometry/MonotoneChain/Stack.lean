import LeanComputationalGeometry.MonotoneChain.Geometry

/-!
# The stack invariant of the monotone chain

A stack is a list with its top first, so the chain it holds is the reversed list. After pushing a
lexicographically increasing sequence of points with `popPush`, the stack satisfies `ChainInv`:

* it is nonempty and strictly decreasing from the top (`StackDesc`), so the chain increases;
* it holds only points pushed so far;
* the chain turns strictly left at every inner vertex (`StackTurns`);
* every point pushed so far, including the ones popped, is on the left of, or on, every edge of
  the chain (`StackEdges`) — popped points are not lost outside the chain;
* its bottom is the least point pushed, its top the greatest.

`popPush_spec` is the preservation step (popping with `orient_pop`, the new edge with
`orient_push_before`, the old edges against the new point with `orient_propagate`), and
`chainInv_halfChainI` the invariant of a whole chain.
-/

namespace ComputationalGeometry

/-- The stack decreases strictly from the top. -/
def StackDesc : List IPoint → Prop
  | b :: a :: rest => lexLt a b ∧ StackDesc (a :: rest)
  | _ => True

/-- The chain held by the stack turns strictly left at every inner vertex. -/
def StackTurns : List IPoint → Prop
  | c :: b :: a :: rest => 0 < orientI a b c ∧ StackTurns (b :: a :: rest)
  | _ => True

/-- Every point satisfying `Q` is on the left of, or on, every edge of the chain. -/
def StackEdges (Q : IPoint → Prop) : List IPoint → Prop
  | b :: a :: rest => (∀ q, Q q → 0 ≤ orientI a b q) ∧ StackEdges Q (a :: rest)
  | _ => True

theorem orientI_self_right (a b : IPoint) : orientI a b b = 0 := by unfold orientI; ring
theorem orientI_self_left (a b : IPoint) : orientI a b a = 0 := by unfold orientI; ring

theorem StackEdges.or {Q R : IPoint → Prop} :
    ∀ {st : List IPoint}, StackEdges Q st → StackEdges R st → StackEdges (fun q => Q q ∨ R q) st
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, ⟨hQ, hQ'⟩, ⟨hR, hR'⟩ =>
    ⟨fun q hq => hq.elim (hQ q) (hR q), StackEdges.or hQ' hR'⟩

theorem StackEdges.mono {Q R : IPoint → Prop} (hRQ : ∀ q, R q → Q q) :
    ∀ {st : List IPoint}, StackEdges Q st → StackEdges R st
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hQ, hQ'⟩ => ⟨fun q hq => hQ q (hRQ q hq), StackEdges.mono hRQ hQ'⟩

/-- A strict left turn of `p` at the top propagates down a convex chain. -/
theorem stackEdges_propagate {p : IPoint} :
    ∀ (rest : List IPoint) (b a : IPoint), StackDesc (b :: a :: rest) →
      StackTurns (b :: a :: rest) → lexLt b p → 0 < orientI a b p →
      StackEdges (· = p) (b :: a :: rest)
  | [], b, a, _, _, _, hp => ⟨fun q hq => hq ▸ hp.le, trivial⟩
  | a' :: rest', b, a, hdesc, hturn, hbp, hp => by
    obtain ⟨hab, hdesc'⟩ := hdesc
    have ha'a : lexLt a' a := hdesc'.1
    have hap : lexLt a p := lexLt_trans hab hbp
    have hp' : 0 < orientI a' a p := orient_propagate ha'a hab hap hturn.1 hp
    exact ⟨fun q hq => hq ▸ hp.le, stackEdges_propagate rest' a a' hdesc' hturn.2 hap hp'⟩

theorem getLast_cons_cons (b a : IPoint) (rest : List IPoint) :
    (b :: a :: rest).getLast (List.cons_ne_nil _ _) = (a :: rest).getLast (List.cons_ne_nil _ _) :=
  List.getLast_cons _

/-- **Preservation step.** Pushing `p` keeps the invariant, with `p` added to the points seen. -/
theorem popPush_spec (P : IPoint → Prop) (p : IPoint) :
    ∀ (st : List IPoint) (hne : st ≠ []), StackDesc st → (∀ x ∈ st, lexLt x p) →
      (∀ x ∈ st, P x) → StackTurns st → StackEdges P st →
      (∀ q, P q → lexLt (st.getLast hne) q ∨ st.getLast hne = q) →
      (∀ q, P q → lexLt (st.head hne) q ∨ st.head hne = q → 0 ≤ orientI (st.head hne) p q) →
      ∃ rest', popPush st p = p :: rest' ∧ ∃ hne' : rest' ≠ [],
        rest'.getLast hne' = st.getLast hne ∧ (∀ x ∈ rest', x ∈ st) ∧
        StackDesc (p :: rest') ∧ StackTurns (p :: rest') ∧
        StackEdges (fun q => P q ∨ q = p) (p :: rest')
  | [], hne, _, _, _, _, _, _, _ => absurd rfl hne
  | [t], _, _, hlt, _, _, _, hbot, htop => by
    refine ⟨[t], rfl, List.cons_ne_nil _ _, rfl, fun x hx => hx,
      ⟨hlt t (List.mem_singleton_self t), trivial⟩, trivial, ⟨fun q hq => ?_, trivial⟩⟩
    rcases hq with hq | rfl
    · exact htop q hq (hbot q hq)
    · exact (orientI_self_right t q).ge
  | t :: a :: rest, _, hdesc, hlt, hmem, hturn, hedges, hbot, htop => by
    have hat : lexLt a t := hdesc.1
    have htp : lexLt t p := hlt t (List.mem_cons_self ..)
    have hap : lexLt a p := hlt a (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    by_cases hpop : orientI a t p ≤ 0
    · -- pop `t` and go on with the stack below it
      have hrec := popPush_spec P p (a :: rest) (List.cons_ne_nil _ _)
        hdesc.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) (by
          unfold StackTurns at hturn
          match rest, hturn with
          | [], _ => trivial
          | _ :: _, h => exact h.2)
        hedges.2 (by rw [← getLast_cons_cons t]; exact hbot)
        (fun q hq haq => orient_pop hat hap haq (hedges.1 q hq) hpop)
      obtain ⟨rest', hpp, hne', hlast, hsub, hd, ht, he⟩ := hrec
      refine ⟨rest', ?_, hne', ?_, fun x hx => List.mem_cons_of_mem _ (hsub x hx), hd, ht, he⟩
      · simp only [popPush, hpop, ↓reduceIte, hpp]
      · rw [hlast]; exact (getLast_cons_cons t a rest).symm
    · -- stop: push `p` above `t`
      have hpos : 0 < orientI a t p := lt_of_not_ge hpop
      refine ⟨t :: a :: rest, by simp only [popPush, hpop, ↓reduceIte], List.cons_ne_nil _ _, rfl,
        fun x hx => hx, ⟨htp, hdesc⟩, ⟨hpos, hturn⟩, ⟨?_, ?_⟩⟩
      · intro q hq
        rcases hq with hq | rfl
        · rcases lexLt_trichotomy q t with hqt | rfl | htq
          · exact orient_push_before hat htp hqt hpos (hedges.1 q hq)
          · exact (orientI_self_left q p).ge
          · exact htop q hq (Or.inl htq)
        · exact (orientI_self_right t q).ge
      · exact StackEdges.or hedges (stackEdges_propagate rest t a hdesc hturn htp hpos)

/-- The invariant of a stack after pushing the points satisfying `P`. -/
structure ChainInv (P : IPoint → Prop) (st : List IPoint) : Prop where
  ne : st ≠ []
  desc : StackDesc st
  mem : ∀ x ∈ st, P x
  turns : StackTurns st
  edges : StackEdges P st
  bot : ∀ q, P q → lexLt (st.getLast ne) q ∨ st.getLast ne = q
  top : ∀ q, P q → lexLt q (st.head ne) ∨ q = st.head ne

theorem ChainInv.congr {P Q : IPoint → Prop} (h : ∀ q, P q ↔ Q q) {st : List IPoint}
    (hI : ChainInv P st) : ChainInv Q st :=
  ⟨hI.ne, hI.desc, fun x hx => (h x).mp (hI.mem x hx), hI.turns,
    StackEdges.mono (fun q hq => (h q).mpr hq) hI.edges,
    fun q hq => hI.bot q ((h q).mpr hq), fun q hq => hI.top q ((h q).mpr hq)⟩

theorem chainInv_singleton (x : IPoint) : ChainInv (· = x) [x] :=
  ⟨List.cons_ne_nil _ _, trivial, fun _ hy => List.mem_singleton.mp hy, trivial,
    trivial, fun _ hq => Or.inr hq.symm, fun _ hq => Or.inr hq⟩

/-- Pushing one more point keeps the invariant. -/
theorem ChainInv.push {P : IPoint → Prop} {st : List IPoint} (hI : ChainInv P st) {p : IPoint}
    (hp : ∀ q, P q → lexLt q p) : ChainInv (fun q => P q ∨ q = p) (popPush st p) := by
  obtain ⟨rest', hpp, hne', hlast, hsub, hd, ht, he⟩ :=
    popPush_spec P p st hI.ne hI.desc (fun x hx => hp x (hI.mem x hx)) hI.mem hI.turns hI.edges
      hI.bot (fun q hq hhq => by
        have h1 := hI.top q hq
        rcases hhq with hhq | rfl
        · rcases h1 with h1 | rfl
          · exact absurd (lexLt_trans h1 hhq) (lexLt_irrefl _)
          · exact absurd hhq (lexLt_irrefl _)
        · exact (orientI_self_left _ p).ge)
  rw [hpp]
  have hlast' : (p :: rest').getLast (List.cons_ne_nil _ _) = st.getLast hI.ne := by
    rw [List.getLast_cons hne', hlast]
  refine ⟨List.cons_ne_nil _ _, hd, ?_, ht, he, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr rfl
    · exact Or.inl (hI.mem x (hsub x hx))
  · intro q hq
    rw [hlast']
    rcases hq with hq | rfl
    · exact hI.bot q hq
    · exact Or.inl (hp _ (hI.mem _ (List.getLast_mem hI.ne)))
  · intro q hq
    rcases hq with hq | rfl
    · exact Or.inl (hp q hq)
    · exact Or.inr rfl

theorem ChainInv.foldl :
    ∀ (xs : List IPoint) {P : IPoint → Prop} {st : List IPoint}, ChainInv P st →
      xs.Pairwise lexLt → (∀ x ∈ xs, ∀ q, P q → lexLt q x) →
      ChainInv (fun q => P q ∨ q ∈ xs) (xs.foldl popPush st)
  | [], _, _, hI, _, _ => hI.congr (fun q => by simp)
  | x :: xs, P, st, hI, hpw, hlt => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
    have h1 := hI.push (p := x) (hlt x (List.mem_cons_self ..))
    have h2 := ChainInv.foldl xs h1 hxs (fun y hy q hq => by
      rcases hq with hq | rfl
      · exact hlt y (List.mem_cons_of_mem _ hy) q hq
      · exact hx y hy)
    exact h2.congr (fun q => by simp only [List.mem_cons]; tauto)

/-- **The invariant of a half chain.** For a strictly increasing nonempty sequence, the stack
built by `halfChainI` satisfies `ChainInv` for the points of the sequence. -/
theorem chainInv_halfChainI {ps : List IPoint} (hne : ps ≠ []) (hpw : ps.Pairwise lexLt) :
    ChainInv (· ∈ ps) (halfChainI ps) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
  have h := ChainInv.foldl xs (chainInv_singleton x) hxs (fun y hy q hq => hq ▸ hx y hy)
  have heq : halfChainI (x :: xs) = xs.foldl popPush [x] := by
    simp only [halfChainI, List.foldl_cons, popPush]
  rw [heq]
  exact h.congr (fun q => by simp only [List.mem_cons])

end ComputationalGeometry
