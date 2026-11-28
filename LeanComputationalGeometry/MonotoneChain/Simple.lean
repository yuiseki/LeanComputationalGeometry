import LeanComputationalGeometry.MonotoneChain.Complete
import LeanComputationalGeometry.Polygon.StrictConvex
import LeanComputationalGeometry.Polygon.ConvexBoundary

/-!
# The monotone chain's hull is a simple counterclockwise polygon

For an input that is not all on one line, the monotone chain returns a ring of at least three
pairwise distinct vertices (`monotoneChainI_nodup`), which is strictly convex, hence a simple
counterclockwise polygon (`monotoneChainI_isSimple`, `monotoneChainI_isCCW`). The two
lower-dimensional cases (fewer than two distinct points, all points collinear) give at most two
vertices and are not polygons; `monotoneChainI_length_le_two_iff` separates them.

Distinctness: the lower chain increases and the upper chain decreases lexicographically, so each
has no repeated vertex; a vertex inside both chains would lie on the segment between the two
extreme points (the lower chain keeps its inner vertices on or right of that chord, the upper on
or left: `orient_chord_nonpos`), inside its own cone — impossible (`cone_no_opposite`).
-/

namespace ComputationalGeometry

/-- The facts about the two chains used by `checkHullI_chains`, collected for reuse. -/
theorem hullChains_facts (ps : List IPoint) (hpw : ps.Pairwise lexLt) (h2 : 2 ≤ ps.length) :
    ∃ m0 M : IPoint,
      AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) (halfChainI ps).reverse ∧
      AllTriples (fun a b c => 0 < orientI a b c) (halfChainI ps).reverse ∧
      AllEdges lexLt (halfChainI ps).reverse ∧
      AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) (halfChainI ps.reverse).reverse ∧
      AllTriples (fun a b c => 0 < orientI a b c) (halfChainI ps.reverse).reverse ∧
      AllEdges (fun u v => lexLt v u) (halfChainI ps.reverse).reverse ∧
      (∀ x ∈ (halfChainI ps).reverse, x ∈ ps) ∧ (∀ x ∈ (halfChainI ps.reverse).reverse, x ∈ ps) ∧
      (∀ q, q ∈ ps → lexLt m0 q ∨ m0 = q) ∧ (∀ q, q ∈ ps → lexLt q M ∨ q = M) ∧ lexLt m0 M ∧
      (halfChainI ps).reverse.head? = some m0 ∧ (halfChainI ps).reverse.getLast? = some M ∧
      (halfChainI ps.reverse).reverse.head? = some M ∧
      (halfChainI ps.reverse).reverse.getLast? = some m0 ∧
      2 ≤ (halfChainI ps).reverse.length ∧ 2 ≤ (halfChainI ps.reverse).reverse.length := by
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
  rw [hUs, ← List.map_reverse]
  refine ⟨m0, M, hLe, hLt, hLi, hUe, hUt, hUd, hLmem, hUmem, hm0, hM, hm0M, ?_, ?_, ?_, ?_, hL2, hU2⟩
  · rw [List.head?_eq_some_head hLne, hLhead]
  · rw [List.getLast?_eq_some_getLast hLne, hLlast]
  · rw [List.head?_eq_some_head hUne, hUhead]
  · rw [List.getLast?_eq_some_getLast hUne, hUlast]


/-! ## The chord -/

/-- At a strict left turn `a → x → b` of an increasing chain, two points `p` before and `q` after
`x` on the left of both edges are on a chord passing on the left of, or through, `x`. -/
theorem orient_chord_nonpos {a x b p q : IPoint} (hax : lexLt a x) (hxb : lexLt x b)
    (hpx : lexLt p x) (hxq : lexLt x q) (hturn : 0 < orientI a x b)
    (hp₁ : 0 ≤ orientI a x p) (hp₂ : 0 ≤ orientI x b p)
    (hq₁ : 0 ≤ orientI a x q) (hq₂ : 0 ≤ orientI x b q) : orientI p q x ≤ 0 := by
  have cast : ∀ u v w : IPoint, 0 ≤ orientI u v w →
      0 ≤ orient u.toPoint2D v.toPoint2D w.toPoint2D := fun u v w h => by
    rw [orient_toPoint2D]; exact_mod_cast h
  have hturn' : 0 < orient a.toPoint2D x.toPoint2D b.toPoint2D := by
    rw [orient_toPoint2D]; exact_mod_cast hturn
  obtain ⟨s₁, t₁, hs₁, ht₁, hp⟩ := cone_of_orient_nonneg hturn' (cast _ _ _ hp₁) (cast _ _ _ hp₂)
  obtain ⟨s₂, t₂, hs₂, ht₂, hq⟩ := cone_of_orient_nonneg hturn' (cast _ _ _ hq₁) (cast _ _ _ hq₂)
  have hpx' := congrArg Point2D.x hp
  have hpy' := congrArg Point2D.y hp
  have hqx' := congrArg Point2D.x hq
  have hqy' := congrArg Point2D.y hq
  simp only [Point2D.x_add, Point2D.y_add, Point2D.x_smul, Point2D.y_smul, Point2D.x_sub,
    Point2D.y_sub, IPoint.x_toPoint2D, IPoint.y_toPoint2D] at hpx' hpy' hqx' hqy'
  -- with `x` at the origin: `U = a - x`, `W = b - x`, `D = cross W U > 0`
  set Ux : ℝ := a.x - x.x
  set Uy : ℝ := a.y - x.y
  set Wx : ℝ := b.x - x.x
  set Wy : ℝ := b.y - x.y
  have hD : 0 < Wx * Uy - Wy * Ux := by
    rw [orient_toPoint2D] at hturn'; simp only [orientI] at hturn'; push_cast at hturn'
    simp only [Ux, Uy, Wx, Wy]; nlinarith
  have hpq : ((orientI p q x : ℤ) : ℝ) = -(s₁ * t₂ - t₁ * s₂) * (Wx * Uy - Wy * Ux) := by
    simp only [orientI]; push_cast
    have e1 : (p.x : ℝ) = x.x + s₁ * Ux + t₁ * Wx := by simp only [Ux, Wx]; linarith
    have e2 : (p.y : ℝ) = x.y + s₁ * Uy + t₁ * Wy := by simp only [Uy, Wy]; linarith
    have e3 : (q.x : ℝ) = x.x + s₂ * Ux + t₂ * Wx := by simp only [Ux, Wx]; linarith
    have e4 : (q.y : ℝ) = x.y + s₂ * Uy + t₂ * Wy := by simp only [Uy, Wy]; linarith
    rw [e1, e2, e3, e4]; ring
  -- the lexicographic sides give `s₁ t₂ - t₁ s₂ ≥ 0`
  have hAx : s₁ * Ux + t₁ * Wx ≤ 0 := by
    have : (p.x : ℝ) ≤ x.x := by unfold lexLt at hpx; exact_mod_cast (by omega : p.x ≤ x.x)
    simp only [Ux, Wx]; linarith
  have hBx : 0 ≤ s₂ * Ux + t₂ * Wx := by
    have : (x.x : ℝ) ≤ q.x := by unfold lexLt at hxq; exact_mod_cast (by omega : x.x ≤ q.x)
    simp only [Ux, Wx]; linarith
  have hUx : Ux ≤ 0 := by
    have : (a.x : ℝ) ≤ x.x := by unfold lexLt at hax; exact_mod_cast (by omega : a.x ≤ x.x)
    simp only [Ux]; linarith
  have hWx : 0 ≤ Wx := by
    have : (x.x : ℝ) ≤ b.x := by unfold lexLt at hxb; exact_mod_cast (by omega : x.x ≤ b.x)
    simp only [Wx]; linarith
  have key : 0 ≤ s₁ * t₂ - t₁ * s₂ := by
    rcases hUx.lt_or_eq with hU | hU
    · have : (s₁ * t₂ - t₁ * s₂) * Ux = t₂ * (s₁ * Ux + t₁ * Wx) - t₁ * (s₂ * Ux + t₂ * Wx) := by
        ring
      nlinarith [mul_nonneg ht₂ (neg_nonneg.mpr hAx), mul_nonneg ht₁ hBx]
    · rcases hWx.lt_or_eq with hW | hW
      · have : (s₁ * t₂ - t₁ * s₂) * Wx = s₁ * (s₂ * Ux + t₂ * Wx) - s₂ * (s₁ * Ux + t₁ * Wx) := by
          ring
        nlinarith [mul_nonneg hs₁ hBx, mul_nonneg hs₂ (neg_nonneg.mpr hAx)]
      · rw [hU, ← hW] at hD; simp at hD
  have : ((orientI p q x : ℤ) : ℝ) ≤ 0 := by rw [hpq]; nlinarith
  exact_mod_cast this

/-- The upper chain's version, by reflection through the origin. -/
theorem orient_chord_nonneg {a x b p q : IPoint} (hax : lexLt x a) (hxb : lexLt b x)
    (hpx : lexLt p x) (hxq : lexLt x q) (hturn : 0 < orientI a x b)
    (hp₁ : 0 ≤ orientI a x p) (hp₂ : 0 ≤ orientI x b p)
    (hq₁ : 0 ≤ orientI a x q) (hq₂ : 0 ≤ orientI x b q) : 0 ≤ orientI p q x := by
  have h := orient_chord_nonpos (a := negP a) (x := negP x) (b := negP b) (p := negP q)
    (q := negP p) (lexLt_negP.mpr hax) (lexLt_negP.mpr hxb) (lexLt_negP.mpr hxq)
    (lexLt_negP.mpr hpx) (by rwa [orientI_negP]) (by rwa [orientI_negP]) (by rwa [orientI_negP])
    (by rwa [orientI_negP]) (by rwa [orientI_negP])
  rw [orientI_negP] at h
  have : orientI q p x = -orientI p q x := by unfold orientI; ring
  linarith


/-! ## Distinct vertices -/

theorem allEdges_pairwise {R : IPoint → IPoint → Prop} (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l : List IPoint}, AllEdges R l → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, ⟨hab, h⟩ => by
    have ih := allEdges_pairwise htrans h
    refine List.Pairwise.cons (fun y hy => ?_) ih
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hab
    · exact htrans _ _ _ hab (List.rel_of_pairwise_cons ih hy)

theorem nodup_of_pairwise_irrefl {R : IPoint → IPoint → Prop} (hirr : ∀ a, ¬ R a a)
    {l : List IPoint} (hl : l.Pairwise R) : l.Nodup :=
  hl.imp fun {a _} h e => by subst e; exact hirr a h

/-- A vertex strictly inside both chains is impossible. -/
theorem nodup_of_chains {ps L U : List IPoint} {m0 M : IPoint}
    (hLe : AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) L)
    (hLt : AllTriples (fun a b c => 0 < orientI a b c) L) (hLi : AllEdges lexLt L)
    (hUe : AllEdges (fun u v => ∀ q, q ∈ ps → 0 ≤ orientI u v q) U)
    (hUt : AllTriples (fun a b c => 0 < orientI a b c) U) (hUd : AllEdges (fun u v => lexLt v u) U)
    (hm0p : m0 ∈ ps) (hMp : M ∈ ps) (hm0M : lexLt m0 M)
    (hLh : L.head? = some m0) (hLl : L.getLast? = some M)
    (hUh : U.head? = some M) (hUl : U.getLast? = some m0) :
    (L.dropLast ++ U.dropLast).Nodup := by
  have hLp : L.Pairwise lexLt := allEdges_pairwise (R := lexLt) (fun _ _ _ h1 h2 => lexLt_trans h1 h2) hLi
  have hUp : U.Pairwise (fun u v => lexLt v u) :=
    allEdges_pairwise (R := fun u v => lexLt v u) (fun _ _ _ h1 h2 => lexLt_trans h2 h1) hUd
  rw [List.nodup_append]
  refine ⟨nodup_of_pairwise_irrefl lexLt_irrefl (hLp.sublist (List.dropLast_sublist _)),
    nodup_of_pairwise_irrefl (R := fun u v => lexLt v u) lexLt_irrefl
      (hUp.sublist (List.dropLast_sublist _)), ?_⟩
  intro x hxL y hyU hxy
  subst hxy
  rw [allEdges_iff] at hLe hLi hUe hUd
  rw [allTriples_iff] at hLt hUt
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
  rw [List.getElem_dropLast] at hyU
  have hiL : i < L.length - 1 := by simpa using hi
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hyU
  rw [List.getElem_dropLast] at hji
  have hjU : j < U.length - 1 := by simpa using hj
  have hL0 : L[0]'(by omega) = m0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hLh; exact Option.some.inj hLh
  have hLn : L[L.length - 1]'(by omega) = M := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hLl
    exact Option.some.inj hLl
  have hU0 : U[0]'(by omega) = M := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hUh; exact Option.some.inj hUh
  have hUn : U[U.length - 1]'(by omega) = m0 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hUl
    exact Option.some.inj hUl
  set x := L[i]
  -- `x` is neither the least nor the greatest point
  have hxM : lexLt x M := by
    rw [← hLn]; exact List.pairwise_iff_getElem.mp hLp i _ _ _ (by omega)
  have hm0x : lexLt m0 U[j] := by
    rw [← hUn]; exact List.pairwise_iff_getElem.mp hUp j _ _ _ (by omega)
  rw [hji] at hm0x
  have hi0 : 0 < i := by
    by_contra h0; have : i = 0 := by omega
    subst this; exact lexLt_irrefl _ (hL0 ▸ hm0x)
  have hj0 : 0 < j := by
    by_contra h0; have : j = 0 := by omega
    subst this; rw [hU0] at hji; exact lexLt_irrefl _ (hji ▸ hxM)
  -- the two turns at `x`
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have tL := hLt k (by omega)
  have tU := hUt l (by omega)
  have eL1 := hLe k (by omega)
  have eL2 := hLe (k + 1) (by omega)
  have eU1 := hUe l (by omega)
  have eU2 := hUe (l + 1) (by omega)
  have iL1 := hLi k (by omega)
  have iL2 := hLi (k + 1) (by omega)
  have dU1 := hUd l (by omega)
  have dU2 := hUd (l + 1) (by omega)
  simp only [hji] at tU eU1 eU2 dU1 dU2
  have c1 := orient_chord_nonpos iL1 iL2 hm0x hxM tL (eL1 m0 hm0p) (eL2 m0 hm0p)
    (eL1 M hMp) (eL2 M hMp)
  have c2 := orient_chord_nonneg dU1 dU2 hm0x hxM tU (eU1 m0 hm0p) (eU2 m0 hm0p)
    (eU1 M hMp) (eU2 M hMp)
  have hzero : orientI m0 M x = 0 := by
    linarith
  -- so `x` is strictly between the extremes, inside its own cone
  have hseg := (onSegI_iff ⟨m0, M⟩ x).mpr
    (onSegI_of_collinear_between hm0M (Or.inl hm0x) (Or.inl hxM) hzero)
  have hne1 : m0.toPoint2D ≠ x.toPoint2D := fun e =>
    lexLt_irrefl _ ((IPoint.toPoint2D_injective e) ▸ hm0x)
  have hne2 : x.toPoint2D ≠ M.toPoint2D := fun e =>
    lexLt_irrefl _ ((IPoint.toPoint2D_injective e) ▸ hxM)
  have hopen : x.toPoint2D ∈ openSegment ℝ m0.toPoint2D M.toPoint2D :=
    mem_openSegment_of_ne_left_right hne1 hne2.symm hseg
  have cast : ∀ u v w : IPoint, 0 ≤ orientI u v w →
      0 ≤ orient u.toPoint2D v.toPoint2D w.toPoint2D := fun u v w h => by
    rw [orient_toPoint2D]; exact_mod_cast h
  have hturn : 0 < orient L[k].toPoint2D x.toPoint2D L[k + 2].toPoint2D := by
    rw [orient_toPoint2D]; exact_mod_cast tL
  exact cone_no_opposite hturn (cast _ _ _ (eL1 m0 hm0p)) (cast _ _ _ (eL2 m0 hm0p))
    (cast _ _ _ (eL1 M hMp)) (cast _ _ _ (eL2 M hMp))
    (fun e => lexLt_irrefl _ ((IPoint.toPoint2D_injective e) ▸ hm0M)) hopen


/-! ## The hull ring -/

/-- **The monotone chain's vertices are pairwise distinct.** -/
theorem monotoneChainI_nodup (S : List IPoint) : (monotoneChainI S).Nodup := by
  have hpw : (sortedPts S).Pairwise lexLt :=
    (pairwise_sortedPts S).imp fun h => ((lexLe_iff _ _).mp h.1).resolve_right h.2
  unfold monotoneChainI
  dsimp only
  split
  next => exact List.nodup_nil
  next a _ => exact List.nodup_singleton a
  next ps h1 h2 =>
    have hlen : 2 ≤ (sortedPts S).length := by
      match hps : sortedPts S with
      | [] => exact absurd hps h1
      | [b] => exact absurd hps (h2 b)
      | _ :: _ :: _ => simp
    obtain ⟨m0, M, hLe, hLt, hLi, hUe, hUt, hUd, hLmem, -, -, -, hm0M, hLh, hLl, hUh, hUl, -, -⟩ :=
      hullChains_facts (sortedPts S) hpw hlen
    have hm0p : m0 ∈ sortedPts S := hLmem m0 (List.mem_of_mem_head? hLh)
    have hMp : M ∈ sortedPts S := hLmem M (List.mem_of_mem_getLast? hLl)
    exact nodup_of_chains hLe hLt hLi hUe hUt hUd hm0p hMp hm0M hLh hLl hUh hUl

theorem toRawPolygon_injective_of_nodup {H : List IPoint} (h : H.Nodup) :
    Function.Injective (toRawPolygon H).vertex := by
  intro i j hij
  rw [toRawPolygon_vertex, toRawPolygon_vertex] at hij
  have := IPoint.toPoint2D_injective hij
  have hi : i.val < H.length := by have := i.isLt; have := toRawPolygon_n H; omega
  have hj : j.val < H.length := by have := j.isLt; have := toRawPolygon_n H; omega
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp this)

/-- **Strict convexity of the hull ring**, when it has at least three vertices. -/
theorem monotoneChainI_strictlyConvex (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length) :
    (toRawPolygon (monotoneChainI S)).StrictlyConvex := by
  obtain ⟨-, hLC, hV, -, -⟩ := checkHullI_sound_polygon h3 (monotoneChainI_valid S)
  exact RawPolygon.strictlyConvex_of hLC hV (toRawPolygon_injective_of_nodup (monotoneChainI_nodup S))

/-- **The hull ring is a simple polygon**, when it has at least three vertices. -/
theorem monotoneChainI_isSimple (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length) :
    (toRawPolygon (monotoneChainI S)).IsSimple := by
  obtain ⟨-, hLC, -, -, -⟩ := checkHullI_sound_polygon h3 (monotoneChainI_valid S)
  exact (monotoneChainI_strictlyConvex S h3).isSimple hLC (by rw [toRawPolygon_n]; exact h3)

/-- **The hull ring is counterclockwise**, when it has at least three vertices. -/
theorem monotoneChainI_isCCW (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length) :
    (toRawPolygon (monotoneChainI S)).IsCCW :=
  (monotoneChainI_strictlyConvex S h3).isCCW (by rw [toRawPolygon_n]; exact h3)


/-- **The hull ring bounds the convex hull.** With at least three vertices, the winding region of
the monotone chain's ring is Mathlib's convex hull of the input. -/
theorem region_monotoneChainI (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length) :
    (toRawPolygon (monotoneChainI S)).region = convexHull ℝ (ptSet S) := by
  obtain ⟨-, hLC, -, -, -⟩ := checkHullI_sound_polygon h3 (monotoneChainI_valid S)
  rw [RawPolygon.region_eq_convexHull (monotoneChainI_strictlyConvex S h3) hLC
    (by rw [toRawPolygon_n]; exact h3), range_toRawPolygon, (monotoneChainI_correct S).2]


/-- **Polygon or lower-dimensional hull.** The monotone chain returns at least three vertices
exactly when the input is not contained in a line (some three input points turn). Otherwise the
hull is empty, a point or a segment (`checkHullI_sound`), not a polygon. -/
theorem three_le_monotoneChainI_iff (S : List IPoint) :
    3 ≤ (monotoneChainI S).length ↔ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, orientI a b c ≠ 0 := by
  constructor
  · intro h3
    have hSC := monotoneChainI_strictlyConvex S h3
    have hsub := (monotoneChainI_correct S).1
    set H := monotoneChainI S
    have hn : (toRawPolygon H).n = H.length := toRawPolygon_n H
    set i0 : Fin (toRawPolygon H).n := ⟨0, by omega⟩
    set i2 : Fin (toRawPolygon H).n := ⟨2, by omega⟩
    have hnext : ((toRawPolygon H).next i0).val = 1 := by
      rw [RawPolygon.val_next_eq_ite]; simp [i0]; omega
    have h := hSC i0 i2 (by simp [Fin.ext_iff, i0, i2])
      (by intro e; have := congrArg Fin.val e; rw [hnext] at this; simp [i2] at this)
    rw [toRawPolygon_vertex_eq, toRawPolygon_vertex_eq, toRawPolygon_vertex_eq, hnext,
      orient_toPoint2D] at h
    refine ⟨getPt H 0, hsub _ ?_, getPt H 1, hsub _ ?_, getPt H 2, hsub _ ?_, fun e => ?_⟩
    · rw [getPt_eq H (by omega)]; exact List.getElem_mem _
    · rw [getPt_eq H (by omega)]; exact List.getElem_mem _
    · rw [getPt_eq H (by omega)]; exact List.getElem_mem _
    · simp only [i0, i2] at h; rw [e] at h; simp at h
  · rintro ⟨a, ha, b, hb, c, hc, habc⟩
    by_contra hlt
    have hv := monotoneChainI_valid S
    match hH : monotoneChainI S, hlt with
    | [], _ =>
      rw [hH] at hv; simp [checkHullI] at hv; subst hv; simp at ha
    | [x], _ =>
      rw [hH] at hv
      simp only [checkHullI, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
      rw [hv.2 a ha, hv.2 b hb, hv.2 c hc] at habc
      exact habc (by unfold orientI; ring)
    | [x, y], _ =>
      rw [hH] at hv
      simp only [checkHullI, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
        List.contains_iff_mem] at hv
      obtain ⟨⟨⟨hxy, -⟩, -⟩, hall⟩ := hv
      have hz : ∀ s ∈ S, orientI x y s = 0 := fun s hs => by
        have := hall s hs
        simp only [onSegI, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1
      exact habc (orientI_eq_zero_of_collinear hxy (hz a ha) (hz b hb) (hz c hc))
    | _ :: _ :: _ :: _, h => exact h (by simp)


/-- **The hull ring's boundary is the frontier of the convex hull.** -/
theorem onBoundary_monotoneChainI_iff (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length)
    (p : Point2D) :
    (toRawPolygon (monotoneChainI S)).OnBoundary p ↔ p ∈ frontier (convexHull ℝ (ptSet S)) := by
  obtain ⟨-, hLC, -, -, -⟩ := checkHullI_sound_polygon h3 (monotoneChainI_valid S)
  rw [RawPolygon.onBoundary_iff_mem_frontier (monotoneChainI_strictlyConvex S h3) hLC
    (by rw [toRawPolygon_n]; exact h3), range_toRawPolygon, (monotoneChainI_correct S).2]

/-- **The hull ring's open region is the interior of the convex hull.** -/
theorem openRegion_monotoneChainI (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length) :
    (toRawPolygon (monotoneChainI S)).openRegion = interior (convexHull ℝ (ptSet S)) := by
  obtain ⟨-, hLC, -, -, -⟩ := checkHullI_sound_polygon h3 (monotoneChainI_valid S)
  rw [RawPolygon.openRegion_eq_interior (monotoneChainI_strictlyConvex S h3) hLC
    (by rw [toRawPolygon_n]; exact h3), range_toRawPolygon, (monotoneChainI_correct S).2]

end ComputationalGeometry
