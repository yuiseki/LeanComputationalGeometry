import LeanComputationalGeometry.MonotoneChain.Windows

/-!
# Completeness of the monotone chain

`monotoneChainI_valid`: for every list of integer points `S`, `checkHullI S (monotoneChainI S)`
holds. Hence `convexHullI` never fails (`convexHullI_complete`), and the monotone chain's output
has the convex hull of the input (`monotoneChainI_correct`), with no run-time check needed.

The proof:

* the sorted, deduplicated input `sortedPts S` is strictly increasing (`ExactSort.lean`);
* the lower chain is the stack of `halfChainI` on it, which satisfies `ChainInv`
  (`Stack.lean`); the upper chain is the lower chain of the point reflection of the reversed
  input (`halfChainI_map_negP`), since reflecting through the origin reverses the
  lexicographic order and keeps orientations;
* both chains turn strictly left, have every input point on the left of every edge, run from the
  least point to the greatest (lower) and back (upper);
* at the two junctions the turn is strict unless every input point lies on one line
  (`junction_pos`); then both chains are a single edge and the output is the segment between the
  extremes, which `checkHullI` accepts as the collinear case;
* the cyclic checks of `checkHullI` are the windows of the glued chains (`Windows.lean`).
-/

namespace ComputationalGeometry

/-! ## Reflection through the origin -/

/-- The point reflected through the origin. -/
def negP (p : IPoint) : IPoint := ⟨-p.x, -p.y⟩

@[simp] theorem negP_negP (p : IPoint) : negP (negP p) = p := by
  obtain ⟨x, y⟩ := p; simp [negP]

theorem orientI_negP (a b c : IPoint) : orientI (negP a) (negP b) (negP c) = orientI a b c := by
  unfold orientI negP; ring

theorem lexLt_negP {a b : IPoint} : lexLt (negP a) (negP b) ↔ lexLt b a := by
  unfold lexLt negP; dsimp only; omega

theorem popPush_map_negP :
    ∀ (st : List IPoint) (p : IPoint), popPush (st.map negP) (negP p) = (popPush st p).map negP
  | [], _ => rfl
  | [_], _ => rfl
  | b :: a :: rest, p => by
    simp only [List.map_cons, popPush, orientI_negP]
    split_ifs
    · exact popPush_map_negP (a :: rest) p
    · rfl

theorem foldl_popPush_map_negP : ∀ (ps st : List IPoint),
    (ps.map negP).foldl popPush (st.map negP) = (ps.foldl popPush st).map negP
  | [], _ => rfl
  | p :: ps, st => by
    simp only [List.map_cons, List.foldl_cons, popPush_map_negP]
    exact foldl_popPush_map_negP ps _

theorem halfChainI_map_negP (ps : List IPoint) :
    halfChainI (ps.map negP) = (halfChainI ps).map negP := by
  simpa [halfChainI] using foldl_popPush_map_negP ps []

/-! ## Windows of mapped lists -/

theorem allEdges_map (f : IPoint → IPoint → Prop) (g : IPoint → IPoint) :
    ∀ l : List IPoint, AllEdges f (l.map g) ↔ AllEdges (fun a b => f (g a) (g b)) l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    simp only [List.map_cons, AllEdges]
    rw [← List.map_cons, allEdges_map f g (b :: rest)]

theorem allTriples_map (f : IPoint → IPoint → IPoint → Prop) (g : IPoint → IPoint) :
    ∀ l : List IPoint, AllTriples f (l.map g) ↔ AllTriples (fun a b c => f (g a) (g b) (g c)) l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | [_, _] => Iff.rfl
  | a :: b :: c :: rest => by
    simp only [List.map_cons, AllTriples]
    rw [← List.map_cons, ← List.map_cons, allTriples_map f g (b :: c :: rest)]

theorem AllEdges.mono {f f' : IPoint → IPoint → Prop} (h : ∀ a b, f a b → f' a b) :
    ∀ {l : List IPoint}, AllEdges f l → AllEdges f' l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h₁, h₂⟩ => ⟨h _ _ h₁, AllEdges.mono h h₂⟩

theorem AllTriples.mono {g g' : IPoint → IPoint → IPoint → Prop} (h : ∀ a b c, g a b c → g' a b c) :
    ∀ {l : List IPoint}, AllTriples g l → AllTriples g' l
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: _ :: _ :: _, ⟨h₁, h₂⟩ => ⟨h _ _ _ h₁, AllTriples.mono h h₂⟩

/-! ## Junctions and collinearity -/

/-- Three points on the line through two distinct points have orientation `0`. -/
theorem orientI_eq_zero_of_collinear {a x p q r : IPoint} (hax : a ≠ x)
    (hp : orientI a x p = 0) (hq : orientI a x q = 0) (hr : orientI a x r = 0) :
    orientI p q r = 0 := by
  unfold orientI at *
  by_cases hdx : x.x - a.x = 0
  · have hdy : x.y - a.y ≠ 0 := by
      intro hdy; apply hax; obtain ⟨ax, ay⟩ := a; obtain ⟨xx, xy⟩ := x
      simp only [IPoint.mk.injEq] at *; omega
    have : (x.y - a.y) ^ 2 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)) = 0 := by
      linear_combination (x.y - a.y) * (q.y - p.y) * (hr - hp) -
        (x.y - a.y) * (r.y - p.y) * (hq - hp) + 0 * hdx
    have h2 : (x.y - a.y) ^ 2 ≠ 0 := pow_ne_zero 2 hdy
    have := (mul_eq_zero.mp this).resolve_left h2
    linarith
  · have : (x.x - a.x) ^ 2 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)) = 0 := by
      linear_combination (x.x - a.x) * (q.x - p.x) * (hr - hp) -
        (x.x - a.x) * (r.x - p.x) * (hq - hp)
    have h2 : (x.x - a.x) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
    have := (mul_eq_zero.mp this).resolve_left h2
    linarith

/-- **The turn at a junction is strict** unless every point is on the line through `a` and `x`:
both neighbours `a`, `b` of `x` lie on the same lexicographic side of `x`, every point is on the
left of `a → x` and of `x → b`. -/
theorem junction_pos {a x b : IPoint} {Q : IPoint → Prop} (hb : Q b)
    (hside : (lexLt a x ∧ lexLt b x) ∨ (lexLt x a ∧ lexLt x b))
    (h₁ : ∀ q, Q q → 0 ≤ orientI a x q) (h₂ : ∀ q, Q q → 0 ≤ orientI x b q)
    (hnc : ¬ ∀ q, Q q → orientI a x q = 0) : 0 < orientI a x b := by
  rcases (h₁ b hb).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hnc
    intro q hq
    have c₁ := h₂ q hq
    have c₂ := h₁ q hq
    -- with `x` at the origin: `c₁ A + c₂ B = 0` coordinatewise, `A = a - x`, `B = b - x`
    have ex : orientI x b q * (a.x - x.x) + orientI a x q * (b.x - x.x) = 0 := by
      unfold orientI at *; linear_combination (-(q.x - x.x)) * h
    have ey : orientI x b q * (a.y - x.y) + orientI a x q * (b.y - x.y) = 0 := by
      unfold orientI at *; linear_combination (-(q.y - x.y)) * h
    have h0 : (b.x - x.x) * (a.y - x.y) - (b.y - x.y) * (a.x - x.x) = 0 := by
      unfold orientI at h; linarith
    unfold lexLt at hside
    rcases hside with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rcases hb' with hbx | ⟨hbx, hby⟩
      · have : orientI a x q * (b.x - x.x) = 0 := by
          rcases ha with hax | ⟨hax, -⟩ <;> nlinarith
        exact (mul_eq_zero.mp this).resolve_right (by omega)
      · have hax : a.x - x.x = 0 := by
          rw [hbx, sub_self, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left (by omega)
        have hay : a.y < x.y := by rcases ha with ha | ⟨-, ha⟩ <;> omega
        have : orientI a x q * (b.y - x.y) = 0 := by nlinarith
        exact (mul_eq_zero.mp this).resolve_right (by omega)
    · rcases hb' with hbx | ⟨hbx, hby⟩
      · have : orientI a x q * (b.x - x.x) = 0 := by
          rcases ha with hax | ⟨hax, -⟩ <;> nlinarith
        exact (mul_eq_zero.mp this).resolve_right (by omega)
      · have hax : a.x - x.x = 0 := by
          rw [← hbx, sub_self, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left (by omega)
        have hay : x.y < a.y := by rcases ha with ha | ⟨-, ha⟩ <;> omega
        have : orientI a x q * (b.y - x.y) = 0 := by nlinarith
        exact (mul_eq_zero.mp this).resolve_right (by omega)

/-- Collinear points between two extremes are on the segment between them. -/
theorem onSegI_of_collinear_between {a b q : IPoint} (hab : lexLt a b)
    (haq : lexLt a q ∨ a = q) (hqb : lexLt q b ∨ q = b) (h : orientI a b q = 0) :
    onSegI ⟨a, b⟩ q = true := by
  simp only [onSegI, betweenI, Bool.and_eq_true, decide_eq_true_eq]
  unfold orientI at h
  unfold lexLt at hab
  have hx1 : a.x ≤ q.x := by rcases haq with h | rfl <;> [unfold lexLt at h; skip] <;> omega
  have hx2 : q.x ≤ b.x := by rcases hqb with h | rfl <;> [unfold lexLt at h; skip] <;> omega
  refine ⟨⟨h, Or.inl ⟨hx1, hx2⟩⟩, ?_⟩
  rcases hab with hab | ⟨habx, haby⟩
  · rcases le_total a.y b.y with hy | hy
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  · left
    have e1 : q.x = a.x := by omega
    constructor
    · rcases haq with h' | rfl
      · unfold lexLt at h'; omega
      · exact le_rfl
    · rcases hqb with h' | rfl
      · unfold lexLt at h'; omega
      · exact le_rfl

/-! ## The chains of a stack invariant -/

theorem ChainInv.chain_edges {P : IPoint → Prop} {st : List IPoint} (hI : ChainInv P st) :
    AllEdges (fun u v => ∀ q, P q → 0 ≤ orientI u v q) st.reverse := by
  rw [allEdges_reverse]; exact (stackEdges_iff P st).mp hI.edges

theorem ChainInv.chain_turns {P : IPoint → Prop} {st : List IPoint} (hI : ChainInv P st) :
    AllTriples (fun a b c => 0 < orientI a b c) st.reverse := by
  rw [allTriples_reverse]; exact (stackTurns_iff st).mp hI.turns

theorem ChainInv.chain_inc {P : IPoint → Prop} {st : List IPoint} (hI : ChainInv P st) :
    AllEdges lexLt st.reverse := by
  rw [allEdges_reverse]; exact (stackDesc_iff st).mp hI.desc

theorem exists_cons_cons (l : List IPoint) (h : 2 ≤ l.length) : ∃ x y r, l = x :: y :: r := by
  match l, h with
  | x :: y :: r, _ => exact ⟨x, y, r, rfl⟩

theorem exists_cons3 (l : List IPoint) (h : 3 ≤ l.length) : ∃ x y z r, l = x :: y :: z :: r := by
  match l, h with
  | x :: y :: z :: r, _ => exact ⟨x, y, z, r, rfl⟩

theorem exists_append_two (l : List IPoint) (h : 2 ≤ l.length) : ∃ r x y, l = r ++ [x, y] := by
  obtain ⟨x, y, r, hr⟩ := exists_cons_cons l.reverse (by simpa using h)
  refine ⟨r.reverse, y, x, ?_⟩
  rw [← List.reverse_reverse l, hr]; simp

theorem AllEdges.last {f : IPoint → IPoint → Prop} {r : List IPoint} {x y : IPoint}
    (h : AllEdges f (r ++ [x, y])) : f x y := by
  rw [allEdges_iff] at h
  have := h r.length (by simp)
  simpa [List.getElem_append_right] using this

theorem AllTriples.cons3 {g : IPoint → IPoint → IPoint → Prop} {a b c : IPoint} {r : List IPoint}
    (h : AllTriples g (a :: b :: c :: r)) : g a b c := h.1

/-! ## Assembly -/

/-- `checkHullI` on a ring of at least three vertices is the polygon check. -/
theorem checkHullI_of_three (S : List IPoint) {H : List IPoint} (h3 : 3 ≤ H.length) :
    checkHullI S H = (H.all (S.contains ·) && turnsLeftI H && S.all (leftOfAllI H)) := by
  match H, h3 with
  | _ :: _ :: _ :: _, _ => rfl

/-- **The main step.** On a strictly increasing list of at least two points, the two chains
glue to a ring that passes `checkHullI`. -/
theorem checkHullI_chains (S ps : List IPoint) (hmem : ∀ x, x ∈ ps ↔ x ∈ S)
    (hpw : ps.Pairwise lexLt) (h2 : 2 ≤ ps.length) :
    checkHullI S ((halfChainI ps).reverse.dropLast ++ (halfChainI ps.reverse).reverse.dropLast)
      = true := by
  have hne : ps ≠ [] := by rintro rfl; simp at h2
  have hL := chainInv_halfChainI hne hpw
  set qs := ps.reverse.map negP with hqs_def
  have hqne : qs ≠ [] := by simp [qs, hne]
  have hqpw : qs.Pairwise lexLt := by
    rw [hqs_def, List.pairwise_map, List.pairwise_reverse]
    exact hpw.imp fun h => lexLt_negP.mpr h
  have hW := chainInv_halfChainI hqne hqpw
  have hUs : halfChainI ps.reverse = (halfChainI qs).map negP := by
    rw [← halfChainI_map_negP]; congr 1; simp [qs, List.map_map, Function.comp_def]
  rw [hUs, ← List.map_reverse]
  set Ls := halfChainI ps
  set Ws := halfChainI qs
  set L := Ls.reverse with hLdef
  set U := Ws.reverse.map negP with hUdef
  have hqmem : ∀ q, q ∈ ps → negP q ∈ qs := fun q hq => by
    simp only [qs, List.mem_map, List.mem_reverse]; exact ⟨q, hq, rfl⟩
  have hqmem' : ∀ w, w ∈ qs → negP w ∈ ps := fun w hw => by
    simp only [qs, List.mem_map, List.mem_reverse] at hw
    obtain ⟨q, hq, rfl⟩ := hw; simpa using hq
  -- the facts about the two chains
  have hLe : AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) L := hL.chain_edges
  have hLt : AllTriples (fun a b c => 0 < orientI a b c) L := hL.chain_turns
  have hLi : AllEdges lexLt L := hL.chain_inc
  have hUe : AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) U := by
    rw [hUdef, allEdges_map]
    refine AllEdges.mono (fun a b h q hq => ?_) hW.chain_edges
    have := h (negP q) (hqmem q hq)
    rwa [← orientI_negP, negP_negP] at this
  have hUt : AllTriples (fun a b c => 0 < orientI a b c) U := by
    rw [hUdef, allTriples_map]
    exact AllTriples.mono (fun a b c h => by rwa [orientI_negP]) hW.chain_turns
  have hUd : AllEdges (fun u v => lexLt v u) U := by
    rw [hUdef, allEdges_map]
    exact AllEdges.mono (fun a b h => lexLt_negP.mpr h) hW.chain_inc
  have hLmem : ∀ x ∈ L, x ∈ ps := fun x hx => hL.mem x (List.mem_reverse.mp hx)
  have hUmem : ∀ x ∈ U, x ∈ ps := fun x hx => by
    simp only [U, List.mem_map, List.mem_reverse] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hqmem' w (hW.mem w hw)
  -- the extremes
  set m0 := Ls.getLast hL.ne
  set M := Ls.head hL.ne
  have hm0 : ∀ q, q ∈ ps → lexLt m0 q ∨ m0 = q := hL.bot
  have hM : ∀ q, q ∈ ps → lexLt q M ∨ q = M := hL.top
  have hm0M : lexLt m0 M := by
    obtain ⟨x, y, r, hxy⟩ := exists_cons_cons ps h2
    have hxyl : lexLt x y := by rw [hxy] at hpw; exact List.rel_of_pairwise_cons hpw (by simp)
    have h1 := hm0 x (by simp [hxy])
    have h2' := hM y (by simp [hxy])
    rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
    · exact lexLt_trans (lexLt_trans h1 hxyl) h2'
    · exact h2' ▸ lexLt_trans h1 hxyl
    · exact h1 ▸ lexLt_trans hxyl h2'
    · rw [h1, ← h2']; exact hxyl
  have uniq_max : ∀ z, z ∈ ps → (∀ q, q ∈ ps → lexLt q z ∨ q = z) → z = M := by
    intro z hz hzmax
    rcases hM z hz with h | h
    · rcases hzmax M (hL.mem _ (List.head_mem _)) with h' | h'
      · exact absurd h (lexLt_asymm h')
      · exact h'.symm
    · exact h
  have uniq_min : ∀ z, z ∈ ps → (∀ q, q ∈ ps → lexLt z q ∨ z = q) → z = m0 := by
    intro z hz hzmin
    rcases hm0 z hz with h | h
    · rcases hzmin m0 (hL.mem _ (List.getLast_mem _)) with h' | h'
      · exact absurd h (lexLt_asymm h')
      · exact h'
    · exact h.symm
  have hLne : L ≠ [] := by simpa [L] using hL.ne
  have hUne : U ≠ [] := by simpa [U] using hW.ne
  have hLhead : L.head hLne = m0 := by simp [L, m0, List.head_reverse]
  have hLlast : L.getLast hLne = M := by simp [L, M, List.getLast_reverse]
  have hUhead : U.head hUne = M := by
    apply uniq_max
    · exact hUmem _ (List.head_mem _)
    · intro q hq
      simp only [U, List.head_map, List.head_reverse]
      have := hW.bot (negP q) (hqmem q hq)
      rcases this with h | h
      · left; rw [← negP_negP q]; exact lexLt_negP.mpr h
      · right; rw [h, negP_negP]
  have hUlast : U.getLast hUne = m0 := by
    apply uniq_min
    · exact hUmem _ (List.getLast_mem _)
    · intro q hq
      simp only [U, List.getLast_map, List.getLast_reverse]
      have := hW.top (negP q) (hqmem q hq)
      rcases this with h | h
      · left; rw [← negP_negP q]; exact lexLt_negP.mpr h
      · right; rw [← h, negP_negP]
  have hL2 : 2 ≤ L.length := by
    by_contra hlt
    have h1 : L.length = 1 := by have := List.length_pos_of_ne_nil hLne; omega
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h1
    have := hLlast; simp only [hz, List.getLast_singleton] at this
    have h' := hLhead; simp only [hz, List.head_cons] at h'
    exact lexLt_irrefl _ (h' ▸ this ▸ hm0M)
  have hU2 : 2 ≤ U.length := by
    by_contra hlt
    have h1 : U.length = 1 := by have := List.length_pos_of_ne_nil hUne; omega
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h1
    have := hUlast; simp only [hz, List.getLast_singleton] at this
    have h' := hUhead; simp only [hz, List.head_cons] at h'
    exact lexLt_irrefl _ (this ▸ h' ▸ hm0M)
  -- explicit shapes
  obtain ⟨l0, l1, Lr, hLc⟩ := exists_cons_cons L hL2
  obtain ⟨La, la, lM, hLa⟩ := exists_append_two L hL2
  obtain ⟨u0, u1, Ur, hUc⟩ := exists_cons_cons U hU2
  obtain ⟨Ua, ua, um, hUa⟩ := exists_append_two U hU2
  have hl0 : l0 = m0 := by rw [← hLhead]; simp [hLc]
  have hlM : lM = M := by rw [← hLlast]; simp [hLa]
  have hu0 : u0 = M := by rw [← hUhead]; simp [hUc]
  have hum : um = m0 := by rw [← hUlast]; simp [hUa]
  subst hl0 hlM hu0 hum
  have hLdrop : L.dropLast = La ++ [la] := by rw [hLa]; simp
  have hUdrop : U.dropLast = Ua ++ [ua] := by rw [hUa]; simp
  rw [hLdrop, hUdrop]
  -- every point is on the left of every chain edge
  have edgeFact : ∀ q ∈ S, q ∈ ps := fun q hq => (hmem q).mpr hq
  by_cases hseg : L.length = 2 ∧ U.length = 2
  · -- all points collinear: the segment between the extremes
    obtain ⟨hl, hu⟩ := hseg
    have hLs : L = [m0, M] := by
      have hLr : Lr = [] := by have := hl; rw [hLc] at this; simpa using this
      have h2 : La ++ [la, M] = [m0, l1] := hLa.symm.trans (by rw [hLc, hLr])
      have hLa0 : La = [] := by
        have := congrArg List.length h2; simpa using this
      rw [hLa0] at h2; simp at h2
      rw [hLc, hLr, ← h2.2]
    have hUs : U = [M, m0] := by
      have hUr : Ur = [] := by have := hu; rw [hUc] at this; simpa using this
      have h2 : Ua ++ [ua, m0] = [M, u1] := hUa.symm.trans (by rw [hUc, hUr])
      have hUa0 : Ua = [] := by
        have := congrArg List.length h2; simpa using this
      rw [hUa0] at h2; simp at h2
      rw [hUc, hUr, ← h2.2]
    have hLa' : La ++ [la] = [m0] := by rw [← hLdrop, hLs]; rfl
    have hUa' : Ua ++ [ua] = [M] := by rw [← hUdrop, hUs]; rfl
    rw [hLa', hUa']
    have e1 : ∀ q, q ∈ ps → 0 ≤ orientI m0 M q := by rw [hLs] at hLe; exact hLe.1
    have e2 : ∀ q, q ∈ ps → 0 ≤ orientI M m0 q := by rw [hUs] at hUe; exact hUe.1
    simp only [List.singleton_append, checkHullI, Bool.and_eq_true, bne_iff_ne,
      List.contains_iff_mem, List.all_eq_true]
    refine ⟨⟨⟨fun h => lexLt_irrefl _ (h ▸ hm0M), (hmem _).mp (hLmem _ (by simp [hLs]))⟩,
      (hmem _).mp (hUmem _ (by simp [hUs]))⟩, fun q hq => ?_⟩
    have hq := edgeFact q hq
    have a1 := e1 q hq
    have a2 := e2 q hq
    have hzero : orientI m0 M q = 0 := by
      have : orientI M m0 q = -orientI m0 M q := by unfold orientI; ring
      linarith
    exact onSegI_of_collinear_between hm0M (hm0 q hq) (hM q hq) hzero
  · -- a convex polygon
    have hlen : 5 ≤ L.length + U.length := by omega
    set H := (La ++ [la]) ++ (Ua ++ [ua]) with hH
    have hHne : H ≠ [] := by simp [H]
    have hH3 : 3 ≤ H.length := by
      have h1 : L.length = La.length + 2 := by rw [hLa]; simp
      have h2' : U.length = Ua.length + 2 := by rw [hUa]; simp
      simp [H]; omega
    have hHhead : H.head hHne = m0 := by
      have : La ++ [la] = m0 :: (l1 :: Lr).dropLast := hLdrop.symm.trans (by rw [hLc]; rfl)
      simp only [H, this, List.cons_append, List.head_cons]
    have hHlast : H.getLast hHne = ua := by simp [H]
    have hclose : H ++ [H.head hHne] = (La ++ [la]) ++ U := by
      rw [hHhead]
      have : U = Ua ++ [ua, m0] := hUa
      rw [this]; simp [H]
    have hUc' : U = M :: u1 :: Ur := hUc
    -- a strict triple among the input points: not all of them are collinear
    have hstrict : ∃ x y z, x ∈ ps ∧ y ∈ ps ∧ z ∈ ps ∧ 0 < orientI x y z := by
      by_cases hl3 : 3 ≤ L.length
      · obtain ⟨x, y, z, r, hr⟩ := exists_cons3 L hl3
        have := hLt; rw [hr] at this
        exact ⟨x, y, z, hLmem _ (by simp [hr]), hLmem _ (by simp [hr]), hLmem _ (by simp [hr]),
          this.cons3⟩
      · have hu3 : 3 ≤ U.length := by omega
        obtain ⟨x, y, z, r, hr⟩ := exists_cons3 U hu3
        have := hUt; rw [hr] at this
        exact ⟨x, y, z, hUmem _ (by simp [hr]), hUmem _ (by simp [hr]), hUmem _ (by simp [hr]),
          this.cons3⟩
    have hnc : ∀ a x, a ≠ x → ¬ ∀ q, q ∈ ps → orientI a x q = 0 := by
      intro a x hax hall
      obtain ⟨p1, p2, p3, h1, h2', h3, hpos⟩ := hstrict
      have := orientI_eq_zero_of_collinear hax (hall p1 h1) (hall p2 h2') (hall p3 h3)
      omega
    rw [checkHullI_of_three S hH3]
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    refine ⟨⟨fun v hv => ?_, ?_⟩, fun s hs => ?_⟩
    · -- vertices are input points
      apply (hmem v).mp
      simp only [H, List.mem_append] at hv
      rcases hv with hv | hv
      · exact hLmem v (by
          rw [hLa]; simp only [List.mem_append, List.mem_cons,
            List.not_mem_nil] at hv ⊢; tauto)
      · exact hUmem v (by
          rw [hUa]; simp only [List.mem_append, List.mem_cons,
            List.not_mem_nil] at hv ⊢; tauto)
    · -- strict left turns
      apply turnsLeftI_of_allTriples hHne
      rw [hHlast, hclose, hUc']
      have hLsplit : La ++ [la] ++ M :: u1 :: Ur = La ++ la :: M :: u1 :: Ur := by simp
      have hlastL := (show AllEdges _ (La ++ [la, M]) from hLa ▸ hLe).last
      have hlastLi := (show AllEdges lexLt (La ++ [la, M]) from hLa ▸ hLi).last
      have hfirstU := (show AllEdges _ (M :: u1 :: Ur) from hUc ▸ hUe).1
      have hfirstUd := (show AllEdges (fun u v => lexLt v u) (M :: u1 :: Ur) from hUc ▸ hUd).1
      have hjmax : 0 < orientI la M u1 :=
        junction_pos (Q := (· ∈ ps)) (hUmem _ (by rw [hUc]; simp)) (Or.inl ⟨hlastLi, hfirstUd⟩)
          hlastL hfirstU (hnc la M (fun h => lexLt_irrefl _ (h ▸ hlastLi)))
      have hglue : AllTriples (fun a b c => 0 < orientI a b c) (La ++ la :: M :: u1 :: Ur) :=
        AllTriples.glue La (hLa ▸ hLt) (hUc ▸ hUt) hjmax
      rw [hLsplit]
      have hfront : La ++ la :: M :: u1 :: Ur = m0 :: l1 :: (Lr ++ u1 :: Ur) := by
        have : La ++ la :: M :: u1 :: Ur = L ++ u1 :: Ur := by rw [hLa]; simp
        rw [this, hLc]; simp
      rw [hfront] at hglue ⊢
      refine ⟨?_, hglue⟩
      -- the junction at the least point
      have hlastU := (show AllEdges _ (Ua ++ [ua, m0]) from hUa ▸ hUe).last
      have hlastUd := (show AllEdges (fun u v => lexLt v u) (Ua ++ [ua, m0]) from hUa ▸ hUd).last
      have hfirstL := (show AllEdges _ (m0 :: l1 :: Lr) from hLc ▸ hLe).1
      have hfirstLi := (show AllEdges lexLt (m0 :: l1 :: Lr) from hLc ▸ hLi).1
      exact junction_pos (Q := (· ∈ ps)) (hLmem _ (by rw [hLc]; simp))
        (Or.inr ⟨hlastUd, hfirstLi⟩) hlastU hfirstL
        (hnc ua m0 (fun h => lexLt_irrefl _ (h ▸ hlastUd)))
    · -- every input point on the left of every edge
      apply leftOfAllI_of_allEdges hHne
      rw [hclose, hUc']
      have hlast : AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) ((La ++ [la]) ++ [M]) := by
        have : (La ++ [la]) ++ [M] = L := by rw [hLa]; simp
        rw [this]; exact hLe
      have hglue := AllEdges.glue (La ++ [la]) hlast (hUc ▸ hUe)
      exact AllEdges.mono (fun a b h => h s (edgeFact s hs)) hglue

/-! ## The theorems -/

/-- **Completeness of the monotone chain.** The output always passes the certificate check. -/
theorem monotoneChainI_valid (S : List IPoint) : checkHullI S (monotoneChainI S) = true := by
  have hmem := mem_sortedPts S
  have hpw : (sortedPts S).Pairwise lexLt :=
    (pairwise_sortedPts S).imp fun h => ((lexLe_iff _ _).mp h.1).resolve_right h.2
  unfold monotoneChainI
  dsimp only
  split
  next h =>
    have : S = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
      rw [← hmem, h] at hs; simp at hs
    subst this; rfl
  next a h =>
    simp only [checkHullI, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, beq_iff_eq]
    refine ⟨(hmem a).mp (by simp [h]), fun s hs => ?_⟩
    have := (hmem s).mpr hs; rw [h] at this; simpa using this
  next ps h1 h2 =>
    apply checkHullI_chains S (sortedPts S) hmem hpw
    match hps : sortedPts S with
    | [] => exact absurd hps h1
    | [b] => exact absurd hps (h2 b)
    | _ :: _ :: _ => simp

/-- **`convexHullI` never fails**: it returns the monotone chain's output. -/
theorem convexHullI_eq (S : List IPoint) : convexHullI S = some (monotoneChainI S) := by
  simp [convexHullI, monotoneChainI_valid]

theorem convexHullI_complete (S : List IPoint) : ∃ H, convexHullI S = some H :=
  ⟨_, convexHullI_eq S⟩

/-- **Correctness of the monotone chain**, with no run-time check: its vertices are input points
and its convex hull is the convex hull of the input. -/
theorem monotoneChainI_correct (S : List IPoint) :
    (∀ v ∈ monotoneChainI S, v ∈ S) ∧
      convexHull ℝ (ptSet (monotoneChainI S)) = convexHull ℝ (ptSet S) := by
  obtain ⟨h1, h2⟩ := checkHullI_sound (monotoneChainI_valid S)
  exact ⟨h1, h2.symm⟩

end ComputationalGeometry
