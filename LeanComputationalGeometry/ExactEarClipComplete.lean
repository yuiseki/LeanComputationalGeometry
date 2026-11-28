import LeanComputationalGeometry.ExactEarClip
import LeanComputationalGeometry.Polygon.EraseVertex

/-!
# Completeness of integer ear clipping

`earClipI_sound` (in `ExactEarClip.lean`) says that whatever `earClipI` returns is a valid
triangulation. This file proves the converse direction: on every simple counterclockwise ring
`earClipI` returns a triangulation, with exactly `n - 2` triangles.

* `isEarAtI_iff`: the executable ear test `isEarAtI` decides `RawPolygon.IsEar`;
* `findEarI_isSome`: `findEarI` finds an ear whenever there is one;
* `earClipI_complete`: if `isSimpleI ps` and `0 < signedArea2I ps`, then `earClipI ps = some ts`
  with `ts.length = ps.length - 2`.

The proof follows the real-valued ear clipping (`Polygon/EarClip.lean`) step by step. The ring
that `earClipI` keeps is a list of `(originalIndex, point)` pairs, `ringPoly r` its polygon.
Removing the ear in place (`List.eraseIdx`) is `RawPolygon.removeEar` up to a relabelling
(`RawPolygon.relabelEraseIdx`), so simplicity and the counterclockwise orientation carry over,
and the Two Ears Theorem (`IsSimple.exists_ear`) provides the next ear.
-/

namespace ComputationalGeometry

open RawPolygon

/-- The polygon of a ring of `(originalIndex, point)` pairs. -/
noncomputable def ringPoly (r : List (Nat × IPoint)) : RawPolygon := toRawPolygon (r.map Prod.snd)

theorem ringPoly_n (r : List (Nat × IPoint)) : (ringPoly r).n = r.length := by
  simp [ringPoly, toRawPolygon, RawPolygon.ofList]

theorem ringPoly_vertex (r : List (Nat × IPoint)) (j : Fin (ringPoly r).n) :
    (ringPoly r).vertex j = (r[j.val]'(by have := j.isLt; have := ringPoly_n r; omega)).2.toPoint2D := by
  change ((r.map Prod.snd).map IPoint.toPoint2D).get ⟨j.val, _⟩ = _
  simp only [List.get_eq_getElem, List.getElem_map]

theorem ringPoly_prev_val (r : List (Nat × IPoint)) (j : Fin (ringPoly r).n) :
    ((ringPoly r).prev j).val = prevIdx r.length j.val := by
  rw [val_prev_eq_ite]
  have := ringPoly_n r
  simp only [prevIdx, beq_iff_eq]
  split_ifs <;> omega

theorem ringPoly_next_val (r : List (Nat × IPoint)) (j : Fin (ringPoly r).n) :
    ((ringPoly r).next j).val = nextIdx r.length j.val := by
  rw [val_next_eq_ite]
  have := ringPoly_n r
  simp only [nextIdx, beq_iff_eq]
  split_ifs <;> omega

private theorem prevIdx_lt' {n k : Nat} (hk : k < n) : prevIdx n k < n := by
  simp only [prevIdx, beq_iff_eq]
  split_ifs <;> omega

private theorem nextIdx_lt' {n k : Nat} (hk : k < n) : nextIdx n k < n := by
  simp only [nextIdx, beq_iff_eq]
  split_ifs <;> omega

/-- The ear triangle of `ringPoly r` at `k` is the integer triangle of the ring entries before, at
and after `k`. -/
theorem ringPoly_earTriangle (r : List (Nat × IPoint)) (k : Nat) (hk : k < r.length) :
    (ringPoly r).earTriangle ⟨k, by rw [ringPoly_n]; exact hk⟩ =
      (ITriangle.mk (r[prevIdx r.length k]'(prevIdx_lt' hk)).2 (r[k]'hk).2
        (r[nextIdx r.length k]'(nextIdx_lt' hk)).2).toTriangle := by
  simp only [earTriangle, prevVertex, nextVertex, ringPoly_vertex, ITriangle.toTriangle]
  congr 3 <;> simp only [ringPoly_prev_val, ringPoly_next_val]

/-- The executable ear test decides `IsEar` on the ring's polygon. -/
theorem isEarAtI_iff (r : List (Nat × IPoint)) (k : Nat) (h3 : 3 ≤ r.length) (hk : k < r.length) :
    isEarAtI r k = true ↔ (ringPoly r).IsEar ⟨k, by rw [ringPoly_n]; exact hk⟩ := by
  set i : Fin (ringPoly r).n := ⟨k, by rw [ringPoly_n]; exact hk⟩ with hi
  have hpi := prevIdx_lt' hk
  have hni := nextIdx_lt' hk
  set T : ITriangle := ITriangle.mk (r[prevIdx r.length k]'hpi).2 (r[k]'hk).2
    (r[nextIdx r.length k]'hni).2 with hT
  have hET : (ringPoly r).earTriangle i = T.toTriangle := ringPoly_earTriangle r k hk
  have hconv : (ringPoly r).ConvexVertex i ↔ 0 < orientI T.a T.b T.c := by
    show 0 < orient ((ringPoly r).earTriangle i).a ((ringPoly r).earTriangle i).b
      ((ringPoly r).earTriangle i).c ↔ _
    rw [hET]
    simp only [ITriangle.toTriangle, orient_toPoint2D]
    exact_mod_cast Iff.rfl
  have hcond : ¬ ((decide (r.length < 3) || decide (r.length ≤ k)) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
  unfold isEarAtI
  simp only [hcond, ↓reduceIte, List.getElem?_eq_getElem hpi, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hni, Bool.false_eq_true]
  by_cases hpos : 0 < orientI (r[prevIdx r.length k]'hpi).2 (r[k]'hk).2 (r[nextIdx r.length k]'hni).2
  · simp only [hpos, ↓reduceIte, List.all_eq_true, List.mem_range]
    have hccw : T.isCCW = true := by simpa [ITriangle.isCCW] using hpos
    constructor
    · intro hall
      refine ⟨hconv.mpr hpos, fun j hjp hji hjn hmem => ?_⟩
      have hj : j.val < r.length := by have := j.isLt; have := ringPoly_n r; omega
      have h := hall j.val hj
      have hjp' : j.val ≠ prevIdx r.length k := by
        intro h'; apply hjp; ext; rw [ringPoly_prev_val]; exact h'
      have hji' : j.val ≠ k := by intro h'; apply hji; ext; exact h'
      have hjn' : j.val ≠ nextIdx r.length k := by
        intro h'; apply hjn; ext; rw [ringPoly_next_val]; exact h'
      have hc : (j.val == prevIdx r.length k || j.val == k || j.val == nextIdx r.length k) = false := by
        simp [hjp', hji', hjn']
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hj,
        Bool.not_eq_true'] at h
      rw [hET, ringPoly_vertex, ITriangle.mem_toSet_iff T hccw] at hmem
      change T.containsTest _ = false at h
      rw [hmem] at h
      cases h
    · rintro ⟨-, hempty⟩ j hj
      split_ifs with hcase
      · rfl
      · simp only [List.getElem?_eq_getElem hj, Bool.not_eq_true']
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcase
        obtain ⟨⟨hjp', hji'⟩, hjn'⟩ := hcase
        set jj : Fin (ringPoly r).n := ⟨j, by rw [ringPoly_n]; exact hj⟩
        have hne := hempty jj
          (by intro h'; exact hjp' ((congrArg Fin.val h').trans (ringPoly_prev_val r i)))
          (by intro h'; apply hji'; exact congrArg Fin.val h')
          (by intro h'; exact hjn' ((congrArg Fin.val h').trans (ringPoly_next_val r i)))
        rw [hET, ringPoly_vertex, ITriangle.mem_toSet_iff T hccw] at hne
        simpa using hne
  · simp only [hpos, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun h => hpos (hconv.mp h.convex)

private theorem findEarAux_isSome (r : List (Nat × IPoint)) :
    ∀ m, m ≤ r.length → (∃ j, r.length - m ≤ j ∧ j < r.length ∧ isEarAtI r j = true) →
      ∃ k, findEarAux r m = some k := by
  intro m
  induction m with
  | zero => rintro - ⟨j, h1, h2, -⟩; omega
  | succ m ih =>
    rintro hm ⟨j, h1, h2, hj⟩
    simp only [findEarAux]
    split_ifs with hear
    · exact ⟨_, rfl⟩
    · apply ih (by omega)
      refine ⟨j, ?_, h2, hj⟩
      by_contra hlt
      have : j = r.length - (m + 1) := by omega
      exact hear (this ▸ hj)

/-- `findEarI` finds an ear whenever the ring has one. -/
theorem findEarI_isSome (r : List (Nat × IPoint)) {j : Nat} (hj : j < r.length)
    (hear : isEarAtI r j = true) : ∃ k, findEarI r = some k :=
  findEarAux_isSome r r.length le_rfl ⟨j, by omega, hj, hear⟩

theorem findEarI_spec (r : List (Nat × IPoint)) {k : Nat} (h : findEarI r = some k) :
    k < r.length ∧ isEarAtI r k = true := by
  have key : ∀ m, m ≤ r.length → findEarAux r m = some k → k < r.length ∧ isEarAtI r k = true := by
    intro m
    induction m with
    | zero => intro _ h; simp [findEarAux] at h
    | succ m ih =>
      intro hm h
      simp only [findEarAux] at h
      split_ifs at h with hear
      · cases h; exact ⟨by omega, hear⟩
      · exact ih (by omega) h
  exact key r.length le_rfl h

/-- The shoelace sum of three points is their orientation. -/
theorem signedArea2I_three (a b c : IPoint) : signedArea2I [a, b, c] = orientI a b c := by
  simp only [signedArea2I, sumEdges, sumEdgesAux, crossI, orientI]
  ring

private theorem ringPoly_eraseIdx (r : List (Nat × IPoint)) (k : Nat) :
    ringPoly (r.eraseIdx k) = RawPolygon.ofList (((r.map Prod.snd).map IPoint.toPoint2D).eraseIdx k) := by
  simp only [ringPoly, toRawPolygon, List.eraseIdx_map]

/-- The induction behind `earClipI_complete`: on a simple counterclockwise ring, with enough fuel,
the loop returns `n - 2` triangles. -/
theorem earClipAuxI_complete :
    ∀ (m : Nat) (r : List (Nat × IPoint)), r.length ≤ m + 3 → (ringPoly r).IsSimple →
      (ringPoly r).IsCCW → ∃ ts, earClipAuxI (m + 1) r = some ts ∧ ts.length = r.length - 2 := by
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro r hlen hS hccw
    have h3 : 3 ≤ r.length := by have := hS.three_le; rwa [ringPoly_n] at this
    by_cases h3' : r.length = 3
    · obtain ⟨p0, p1, p2, rfl⟩ := List.length_eq_three.mp h3'
      have hpos : 0 < orientI p0.2 p1.2 p2.2 := by
        have h := hccw
        simp only [RawPolygon.IsCCW, ringPoly, signedArea2_toRawPolygon] at h
        simpa [signedArea2I_three] using h
      refine ⟨[(p0.1, p1.1, p2.1)], ?_, rfl⟩
      simp [earClipAuxI, hpos]
  -- the zero case cannot have more than three vertices
  · omega
  -- four vertices or more
  · have h4 : 4 ≤ r.length := by omega
    have h4' : 4 ≤ (ringPoly r).n := by rw [ringPoly_n]; exact h4
    have hJ := hS.windsZeroOrOne_of_isCCW hccw
    obtain ⟨i, hi⟩ := hS.exists_ear hJ h4'
    have hiv : i.val < r.length := by have := i.isLt; have := ringPoly_n r; omega
    have hearI : isEarAtI r i.val = true := (isEarAtI_iff r i.val h3 hiv).mpr hi
    obtain ⟨k, hk⟩ := findEarI_isSome r hiv hearI
    obtain ⟨hkl, hkear⟩ := findEarI_spec r hk
    have hE := (isEarAtI_iff r k h3 hkl).mp hkear
    set kk : Fin (ringPoly r).n := ⟨k, by rw [ringPoly_n]; exact hkl⟩
    -- the smaller ring is simple and counterclockwise
    have hSr := hE.isSimple_removeEar hS h4'
    have hJr := hE.windsZeroOrOne_removeEar hS h4' hJ
    have hccwr := hSr.isCCW_of_windsZeroOrOne hJr
    have hL : k < ((r.map Prod.snd).map IPoint.toPoint2D).length := by simpa using hkl
    let ρ := relabelEraseIdx ((r.map Prod.snd).map IPoint.toPoint2D) k hL
    have hS' : (ringPoly (r.eraseIdx k)).IsSimple := by
      rw [ringPoly_eraseIdx]; exact ρ.isSimple hSr
    have hccw' : (ringPoly (r.eraseIdx k)).IsCCW := by
      rw [ringPoly_eraseIdx]; show 0 < _; rw [ρ.signedArea2_eq]; exact hccwr
    have hlen' : (r.eraseIdx k).length = r.length - 1 := List.length_eraseIdx_of_lt hkl
    obtain ⟨rest, hrest, hrestlen⟩ := ih (r.eraseIdx k) (by omega) hS' hccw'
    refine ⟨((r[prevIdx r.length k]'(prevIdx_lt' hkl)).1, (r[k]'hkl).1,
      (r[nextIdx r.length k]'(nextIdx_lt' hkl)).1) :: rest, ?_, ?_⟩
    · have hn3 : ¬ r.length < 3 := by omega
      rw [earClipAuxI]
      simp only [hn3, h3', ↓reduceIte, hk, List.getElem?_eq_getElem (prevIdx_lt' hkl),
        List.getElem?_eq_getElem hkl, List.getElem?_eq_getElem (nextIdx_lt' hkl), hrest]
      intro p0 p1 p2 h
      rw [h] at h3'
      simp at h3'
    · simp only [List.length_cons, hrestlen, hlen']
      omega

private theorem map_snd_zipWithIndexAux (b : Nat) (ps : List IPoint) :
    (zipWithIndexAux b ps).map Prod.snd = ps := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih => simp [zipWithIndexAux, ih]

/-- **Completeness of integer ear clipping.** On a simple counterclockwise ring, `earClipI`
returns a triangulation, with `n - 2` triangles. With `earClipI_region_and_disjoint` the
triangles cover the polygon's region with disjoint interiors. -/
theorem earClipI_complete {ps : List IPoint} (hS : isSimpleI ps = true)
    (hccw : 0 < signedArea2I ps) :
    ∃ ts, earClipI ps = some ts ∧ ts.length = ps.length - 2 := by
  have hS' : (toRawPolygon ps).IsSimple := (isSimpleI_iff ps).mpr hS
  have h3 : 3 ≤ ps.length := by
    have := hS'.three_le; simpa [toRawPolygon, RawPolygon.ofList] using this
  have hz : (zipWithIndexAux 0 ps).map Prod.snd = ps := map_snd_zipWithIndexAux 0 ps
  have hzl : (zipWithIndexAux 0 ps).length = ps.length := by
    simpa using congrArg List.length hz
  have hP : ringPoly (zipWithIndexAux 0 ps) = toRawPolygon ps := by rw [ringPoly, hz]
  obtain ⟨m, hm⟩ : ∃ m, ps.length = m + 1 := ⟨ps.length - 1, by omega⟩
  obtain ⟨ts, hts, hlen⟩ := earClipAuxI_complete m (zipWithIndexAux 0 ps) (by omega)
    (hP ▸ hS') (by
      rw [hP]; show 0 < _; rw [signedArea2_toRawPolygon]; exact_mod_cast hccw)
  refine ⟨ts, ?_, by rw [hlen, hzl]⟩
  rw [earClipI, hm]
  exact hts

/-- `earClipI` succeeds on a simple ring exactly when the ring is counterclockwise. -/
theorem earClipI_isSome_iff {ps : List IPoint} (hS : isSimpleI ps = true) :
    (∃ ts, earClipI ps = some ts) ↔ 0 < signedArea2I ps := by
  constructor
  · rintro ⟨ts, hts⟩
    obtain ⟨tsFin, -, hTri⟩ := checkTriangulationI_sound (earClipI_sound ps ts hts)
    have h3 : 3 ≤ (toRawPolygon ps).n := ((isSimpleI_iff ps).mpr hS).three_le
    have := hTri.polygon_isCCW h3
    simp only [RawPolygon.IsCCW, signedArea2_toRawPolygon] at this
    exact_mod_cast this
  · intro h
    obtain ⟨ts, hts, -⟩ := earClipI_complete hS h
    exact ⟨ts, hts⟩

end ComputationalGeometry
