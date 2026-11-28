import LeanComputationalGeometry.Polygon.StrictConvex
import LeanComputationalGeometry.Polygon.Certificate

/-!
# The region of a strictly convex polygon is its convex hull

For a strictly convex ring `P` with at least three vertices, the fan from vertex `0`,
triangles `(0, k + 1, k + 2)` for `k < n - 2` (`fanTris`), is a triangulation certificate
(`isTriangulation_fan`): its triangles turn left (strict convexity), and its directed sides
cancel except for the polygon's edges (an index count, `sideCount_fan`).

The certificate theorems then give the region: the winding region of `P` is the union of the fan
triangles, which is the convex hull of the vertices (`region_eq_convexHull`); the fan covers the
hull because every point on the left of all edges lies in the fan triangle of the wedge it falls
in (`mem_fan_of_mem_halfPlanes`).
-/

namespace ComputationalGeometry

open Set Point2D

namespace RawPolygon

variable {P : RawPolygon}

/-- The fan triangles from vertex `0`. -/
def fanTris (P : RawPolygon) : List (Fin P.n × Fin P.n × Fin P.n) :=
  List.ofFn fun k : Fin (P.n - 2) =>
    (⟨0, by have := k.isLt; omega⟩, ⟨k.val + 1, by have := k.isLt; omega⟩,
      ⟨k.val + 2, by have := k.isLt; omega⟩)

/-- A sum over `Fin m` of an indicator that holds for at most one index. -/
private theorem sum_fin_ite_eq (m c : ℕ) :
    (∑ k : Fin m, if k.val = c then (1 : ℕ) else 0) = if c < m then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp
    · intro b _ hb; exact ite_eq_right (fun h => hb (Fin.ext h))
    · simp
  · apply Finset.sum_eq_zero
    intro k _; exact ite_eq_right (by omega)

/-- The directed side counts of the fan. -/
theorem sideCount_fan (h3 : 3 ≤ P.n) (u v : Fin P.n) :
    P.sideCount P.fanTris u v =
      (if u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ P.n - 2 then 1 else 0) +
      (if 1 ≤ u.val ∧ u.val ≤ P.n - 2 ∧ v.val = u.val + 1 then 1 else 0) +
      (if 2 ≤ u.val ∧ u.val ≤ P.n - 1 ∧ v.val = 0 then 1 else 0) := by
  unfold sideCount fanTris
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, Prod.mk.injEq, Fin.ext_iff]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · -- sides `0 → k + 1`
    by_cases hu : u.val = 0
    · have : ∀ k : Fin (P.n - 2), (if 0 = u.val ∧ k.val + 1 = v.val then (1 : ℕ) else 0) =
          if k.val = v.val - 1 then (if 1 ≤ v.val then 1 else 0) else 0 := by
        intro k; split_ifs <;> omega
      rw [Finset.sum_congr rfl fun k _ => this k]
      split_ifs with h1 h2 <;> first | omega | skip
      · rw [sum_fin_ite_eq, ite_eq_left (by omega)]
      · rw [sum_fin_ite_eq, ite_eq_right (by omega)]
      · simp
    · rw [Finset.sum_eq_zero (fun k _ => ite_eq_right (by omega)), ite_eq_right (by omega)]
  · -- sides `k + 1 → k + 2`
    by_cases hv : v.val = u.val + 1 ∧ 1 ≤ u.val
    · have : ∀ k : Fin (P.n - 2), (if k.val + 1 = u.val ∧ k.val + 2 = v.val then (1 : ℕ) else 0) =
          if k.val = u.val - 1 then 1 else 0 := by
        intro k; split_ifs <;> omega
      rw [Finset.sum_congr rfl fun k _ => this k, sum_fin_ite_eq]
      split_ifs <;> omega
    · rw [Finset.sum_eq_zero (fun k _ => ite_eq_right (by omega)), ite_eq_right (by omega)]
  · -- sides `k + 2 → 0`
    by_cases hv : v.val = 0 ∧ 2 ≤ u.val
    · have : ∀ k : Fin (P.n - 2), (if k.val + 2 = u.val ∧ 0 = v.val then (1 : ℕ) else 0) =
          if k.val = u.val - 2 then 1 else 0 := by
        intro k; split_ifs <;> omega
      rw [Finset.sum_congr rfl fun k _ => this k, sum_fin_ite_eq]
      have := u.isLt
      split_ifs <;> omega
    · rw [Finset.sum_eq_zero (fun k _ => ite_eq_right (by omega)), ite_eq_right (by omega)]

/-- **The fan is a triangulation certificate** of a strictly convex ring. -/
theorem isTriangulation_fan (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) :
    P.IsTriangulation P.fanTris where
  isCCW t ht := by
    simp only [fanTris, List.mem_ofFn] at ht
    obtain ⟨k, rfl⟩ := ht
    show 0 < orient _ _ _
    simp only [idxTriangle]
    rw [← orient_rotate]
    have hnext : P.next ⟨k.val + 1, by omega⟩ = ⟨k.val + 2, by omega⟩ := by
      ext; rw [val_next_eq_ite]; split_ifs <;> (simp_all; try omega)
    have := hSC ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
      (by rw [hnext]; simp [Fin.ext_iff])
    rwa [hnext] at this
  sides u v := by
    rw [sideCount_fan h3, sideCount_fan h3]
    simp only [edgeCount, Fin.ext_iff, val_next_eq_ite]
    have hu := u.isLt
    have hv := v.isLt
    split_ifs <;> omega

/-- Every point on the left of all edges lies in a fan triangle. -/
theorem mem_fan_of_mem_halfPlanes (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) {p : Point2D}
    (hp : p ∈ P.halfPlanes) : ∃ t ∈ P.fanTris, p ∈ (P.idxTriangle t).toSet := by
  -- `s k = orient v₀ v_k p`; `s 1 ≥ 0`, `s (n - 1) ≤ 0`
  let v : ℕ → Point2D := fun k => if h : k < P.n then P.vertex ⟨k, h⟩ else 0
  have hv : ∀ k (h : k < P.n), v k = P.vertex ⟨k, h⟩ := fun k h => by simp [v, h]
  let z : Fin P.n := ⟨0, by omega⟩
  -- the least `k ≥ 1` with `s (k + 1) < 0` or `k = n - 2`
  have hex : ∃ k, orient (v 0) (v (k + 2)) p < 0 ∨ k = P.n - 3 := ⟨P.n - 3, Or.inr rfl⟩
  classical
  obtain ⟨k, hk, hkmin⟩ : ∃ k, (orient (v 0) (v (k + 2)) p < 0 ∨ k = P.n - 3) ∧
      ∀ m < k, ¬ (orient (v 0) (v (m + 2)) p < 0 ∨ m = P.n - 3) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hkle : k ≤ P.n - 3 := by
    by_contra h; exact hkmin (P.n - 3) (by omega) (Or.inr rfl)
  -- `s (k + 1) ≥ 0`
  have hs1 : 0 ≤ orient (v 0) (v (k + 1)) p := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0, hv 0 (by omega), hv 1 (by omega)]
      have := hp z
      have hz1 : P.next z = ⟨1, by omega⟩ := by ext; rw [val_next_eq_ite]; simp [z]; omega
      rwa [hz1] at this
    · have := hkmin (k - 1) (by omega)
      push Not at this
      rw [show k - 1 + 2 = k + 1 by omega] at this
      exact this.1
  -- `s (k + 2) ≤ 0`
  have hs2 : orient (v 0) (v (k + 2)) p ≤ 0 := by
    rcases hk with hk | hk
    · exact hk.le
    · rw [hk, show P.n - 3 + 2 = P.n - 1 by omega, hv 0 (by omega), hv (P.n - 1) (by omega)]
      have := hp ⟨P.n - 1, by omega⟩
      have hl : P.next ⟨P.n - 1, by omega⟩ = z := by ext; rw [val_next_eq_ite]; simp [z]; omega
      rw [hl] at this
      have e : orient (P.vertex z) (P.vertex ⟨P.n - 1, by omega⟩) p =
          -orient (P.vertex ⟨P.n - 1, by omega⟩) (P.vertex z) p := by
        simp only [orient, cross, x_sub, y_sub]; ring
      rw [e]; linarith
  refine ⟨(z, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩), ?_, ?_⟩
  · simp only [fanTris, List.mem_ofFn]
    exact ⟨⟨k, by omega⟩, rfl⟩
  · have hccw : (P.idxTriangle (z, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩)).IsCCW :=
      (isTriangulation_fan hSC h3).isCCW _ (by simp only [fanTris, List.mem_ofFn]; exact ⟨⟨k, by omega⟩, rfl⟩)
    rw [Triangle.mem_toSet_iff_containsTest hccw]
    simp only [Triangle.ContainsTest, idxTriangle]
    have hnext : P.next ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩ := by
      ext; rw [val_next_eq_ite]; split_ifs <;> (simp_all; try omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hv 0 (by omega), hv (k + 1) (by omega)] at hs1; exact hs1
    · have := hp ⟨k + 1, by omega⟩; rwa [hnext] at this
    · rw [hv 0 (by omega), hv (k + 2) (by omega)] at hs2
      have e : orient (P.vertex ⟨k + 2, by omega⟩) (P.vertex z) p =
          -orient (P.vertex z) (P.vertex ⟨k + 2, by omega⟩) p := by
        simp only [orient, cross, x_sub, y_sub]; ring
      rw [e]; linarith

/-- **The region of a strictly convex polygon is the convex hull of its vertices.** -/
theorem region_eq_convexHull (hSC : P.StrictlyConvex) (hLC : P.LocallyConvex) (h3 : 3 ≤ P.n) :
    P.region = convexHull ℝ (Set.range P.vertex) := by
  have hS := hSC.isSimple hLC h3
  have hT := isTriangulation_fan hSC h3
  have hV : P.VerticesLeft := fun i j => by
    by_cases h1 : j = i
    · subst h1; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
    by_cases h2 : j = P.next i
    · subst h2; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
    exact (hSC i j h1 h2).le
  ext p
  rw [hT.mem_region_iff hS]
  constructor
  · rintro ⟨t, -, ht⟩
    apply convexHull_min _ (convex_convexHull ℝ _) ht
    rintro _ (rfl | rfl | rfl) <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩
  · intro hp
    rw [← halfPlanes_eq_convexHull hLC hV (by omega)] at hp
    exact mem_fan_of_mem_halfPlanes hSC h3 hp

end RawPolygon

end ComputationalGeometry
