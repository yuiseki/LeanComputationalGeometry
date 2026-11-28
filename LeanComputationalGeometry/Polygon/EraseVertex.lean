import LeanComputationalGeometry.Polygon.RemoveEar

/-!
# Removing a vertex from a list ring

`RawPolygon.removeEar P i` relabels the ring so that vertex `i` comes last and drops it. A program
that stores a ring as a list removes the vertex in place instead, with `List.eraseIdx`. The two
rings differ only by where they start: `relabelEraseIdx` is a `Relabel` from
`ofList (l.eraseIdx k)` to `(ofList l).removeEar k`, so everything a `Relabel` preserves
(simplicity, signed area, winding number, boundary, regions, ears) carries over.
-/

namespace ComputationalGeometry

namespace RawPolygon

/-- The vertices of `removeEar`: vertex `j` of the smaller ring is vertex `j + i + 1` of `P`,
counted cyclically. -/
theorem removeEar_vertex (P : RawPolygon) (i : Fin P.n) (j : Fin (P.removeEar i).n) :
    (P.removeEar i).vertex j =
      P.vertex ⟨(j.val + i.val + 1) % P.n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        rintro h; exact (h ▸ i).elim0))⟩ := by
  obtain ⟨_ | m, v⟩ := P
  · exact i.elim0
  · change v (Fin.castSucc (show Fin m from j) + (i + 1)) = _
    congr 1
    ext
    simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [Nat.add_assoc]
    rfl

/-- The value of the next index of a ring with `n` vertices. -/
theorem val_next_eq_ite (P : RawPolygon) (j : Fin P.n) :
    (P.next j).val = if j.val + 1 = P.n then 0 else j.val + 1 := by
  rw [val_next]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The value of the previous index of a ring with `n` vertices. -/
theorem val_prev_eq_ite (P : RawPolygon) (j : Fin P.n) :
    (P.prev j).val = if j.val = 0 then P.n - 1 else j.val - 1 := by
  have h := P.val_next_eq_ite (P.prev j)
  rw [next_prev] at h
  have := (P.prev j).isLt
  split_ifs at h ⊢ <;> omega

/-- The index map of `relabelEraseIdx`, as a function on values. -/
private def eraseShift (N k j : ℕ) : ℕ := if k ≤ j then j - k else j + N - k

/-- Its inverse. -/
private def eraseUnshift (N k m : ℕ) : ℕ := if m + k < N then m + k else m + k - N

/-- Erasing entry `k` of a list ring is cutting vertex `k` off as an ear, up to where the ring
starts. -/
noncomputable def relabelEraseIdx (l : List Point2D) (k : ℕ) (hk : k < l.length) :
    Relabel (ofList (l.eraseIdx k)) ((ofList l).removeEar ⟨k, hk⟩) := by
  have hQ : (ofList (l.eraseIdx k)).n = l.length - 1 := by
    simp [ofList, List.length_eraseIdx, hk]
  have hR : ((ofList l).removeEar ⟨k, hk⟩).n = l.length - 1 := by
    rw [removeEar_n]; rfl
  set N := l.length - 1 with hN
  have hkN : k ≤ N := by omega
  refine
    { σ :=
        { toFun := fun j => ⟨eraseShift N k j.val, by
            have := j.isLt; unfold eraseShift; split_ifs <;> omega⟩
          invFun := fun m => ⟨eraseUnshift N k m.val, by
            have := m.isLt; unfold eraseUnshift; split_ifs <;> omega⟩
          left_inv := fun j => by
            have := j.isLt
            ext; simp only [eraseShift, eraseUnshift]; split_ifs <;> omega
          right_inv := fun m => by
            have := m.isLt
            ext; simp only [eraseShift, eraseUnshift]; split_ifs <;> omega }
      vertex_eq := ?_
      next_eq := ?_ }
  · intro j
    have hj : j.val < N := by have := j.isLt; omega
    rw [removeEar_vertex]
    change (l.eraseIdx k).get ⟨j.val, _⟩ = l.get ⟨_, _⟩
    simp only [List.get_eq_getElem, List.getElem_eraseIdx, Equiv.coe_fn_mk]
    have hl : (ofList l).n = l.length := rfl
    simp only [hl]
    split_ifs with h
    · congr 1
      have hkj : ¬ k ≤ j.val := by omega
      simp only [eraseShift, hkj, ↓reduceIte]
      rw [show j.val + N - k + k + 1 = j.val + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · congr 1
      have hkj : k ≤ j.val := by omega
      simp only [eraseShift, hkj, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · intro j
    have hj : j.val < N := by have := j.isLt; omega
    ext
    simp only [Equiv.coe_fn_mk]
    rw [val_next_eq_ite, val_next_eq_ite]
    simp only [eraseShift]
    split_ifs <;> omega

end RawPolygon

end ComputationalGeometry
