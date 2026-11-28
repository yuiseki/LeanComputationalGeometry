import LeanComputationalGeometry.Polygon.ConvexRegion

/-!
# Boundary and interior of a strictly convex polygon

For a strictly convex ring `P` with at least three vertices, the polygonal notions agree with the
topological ones on the convex hull `K` of the vertices (which is the region,
`region_eq_convexHull`):

* `mem_edge_of_orient_eq_zero`: a point of `K` on the line of an edge lies on that edge (its
  weights on the other vertices vanish, since those are strictly left of the line);
* `interior_convexHull_eq`: the interior of `K` is the set of points strictly left of every edge;
* `onBoundary_iff_mem_frontier`: the boundary (the union of the edges) is Mathlib's `frontier K`;
* `openRegion_eq_interior`: the open region is `interior K`.
-/

namespace ComputationalGeometry

open Set Point2D

theorem x_sum {ι : Type*} (s : Finset ι) (f : ι → Point2D) : (∑ j ∈ s, f j).x = ∑ j ∈ s, (f j).x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x_add, ih]

theorem y_sum {ι : Type*} (s : Finset ι) (f : ι → Point2D) : (∑ j ∈ s, f j).y = ∑ j ∈ s, (f j).y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, y_add, ih]

/-- Orientation is affine in its last argument. -/
theorem orient_affineCombination {ι : Type*} (a b : Point2D) (s : Finset ι) (v : ι → Point2D)
    (w : ι → ℝ) (hw : s.sum w = 1) :
    orient a b (s.affineCombination ℝ v w) = ∑ j ∈ s, w j * orient a b (v j) := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [orient, cross, x_sub, y_sub, x_sum, y_sum, x_smul, y_smul]
  have e : ∀ j ∈ s, w j * ((b.x - a.x) * ((v j).y - a.y) - (b.y - a.y) * ((v j).x - a.x)) =
      (b.x - a.x) * (w j * (v j).y) - (b.y - a.y) * (w j * (v j).x) +
        ((b.y - a.y) * a.x - (b.x - a.x) * a.y) * w j := fun j _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hw]
  ring

/-- The interior of a closed half-plane is the open half-plane. -/
theorem interior_halfPlane {a b : Point2D} (hab : a ≠ b) :
    interior {x | 0 ≤ orient a b x} = {x | 0 < orient a b x} := by
  have hcont : Continuous fun x => orient a b x := by
    unfold orient cross; fun_prop
  apply Subset.antisymm
  · intro x hx
    have hx0 : 0 ≤ orient a b x := interior_subset (s := {x | 0 ≤ orient a b x}) hx
    rcases hx0.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      set n : Point2D := Point2D.mk (-(b.y - a.y)) (b.x - a.x)
      set δ := ε / (2 * (‖n‖ + 1))
      have hδ : 0 < δ := by positivity
      have hy : x + (-δ) • n ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos hδ]
        have : δ * ‖n‖ ≤ ε / 2 := by
          simp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [norm_nonneg n]
        linarith
      have hval : orient a b (x + (-δ) • n) = orient a b x - δ * sqDist b a := by
        simp only [orient, cross, sqDist, x_add, y_add, x_smul, y_smul, x_sub, y_sub, n, x_mk,
          y_mk]; ring
      have hpos : 0 < sqDist b a := lt_of_le_of_ne (sqDist_nonneg b a)
        (fun e => hab ((sqDist_eq_zero b a).mp e.symm).symm)
      have := hball hy
      simp only [mem_ofPred_eq] at this
      rw [hval, ← h] at this
      nlinarith
  · exact interior_maximal (t := {x | 0 < orient a b x}) (s := {x | 0 ≤ orient a b x})
      (fun x (hx : 0 < orient a b x) => (le_of_lt hx : 0 ≤ orient a b x))
      (isOpen_lt continuous_const hcont)

namespace RawPolygon

variable {P : RawPolygon}

/-- **A point of the hull on the line of an edge lies on the edge.** -/
theorem mem_edge_of_orient_eq_zero (hSC : P.StrictlyConvex) (hLC : P.LocallyConvex) {p : Point2D}
    (hp : p ∈ convexHull ℝ (Set.range P.vertex)) (i : Fin P.n)
    (h0 : orient (P.vertex i) (P.vertex (P.next i)) p = 0) : p ∈ (P.edge i).toSet := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hp
  rw [orient_affineCombination _ _ _ _ _ hw1] at h0
  have hV : ∀ j, 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) (P.vertex j) := fun j => by
    by_cases h1 : j = i
    · subst h1; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
    by_cases h2 : j = P.next i
    · subst h2; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
    exact (hSC i j h1 h2).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw0 j hj) (hV j)).mp h0
  -- weights vanish off the edge
  have hoff : ∀ j ∈ s, j ≠ i → j ≠ P.next i → w j = 0 := fun j hj h1 h2 => by
    have := hzero j hj
    exact (mul_eq_zero.mp this).resolve_right (hSC i j h1 h2).ne'
  have hin : i ≠ P.next i := fun e => vertex_next_ne hLC i (congrArg P.vertex e).symm
  set w' : Fin P.n → ℝ := fun j => if j ∈ s then w j else 0 with hw'
  set α := w' i
  set β := w' (P.next i)
  have hzero' : ∀ c ∈ s, c ≠ i ∧ c ≠ P.next i → w' c = 0 := fun c hc hne => by
    simp only [w', hc, ↓reduceIte]; exact hoff c hc hne.1 hne.2
  have hsum : ∀ f : Fin P.n → Point2D, ∑ j ∈ s, w j • f j = α • f i + β • f (P.next i) := by
    intro f
    rw [Finset.sum_congr rfl (fun j hj => by rw [show w j = w' j by simp [w', hj]])]
    exact Finset.sum_eq_add i (P.next i) hin (fun c hc hne => by rw [hzero' c hc hne, zero_smul])
      (fun h => by simp [w', h]) (fun h => by simp [w', h])
  have hab : α + β = 1 := by
    rw [← hw1, Finset.sum_congr rfl (fun j hj => by rw [show w j = w' j by simp [w', hj]])]
    exact (Finset.sum_eq_add i (P.next i) hin hzero' (fun h => by simp [w', h])
      (fun h => by simp [w', h])).symm
  have hα : 0 ≤ α := by simp only [α, w']; split_ifs with h; exacts [hw0 i h, le_rfl]
  have hβ : 0 ≤ β := by simp only [β, w']; split_ifs with h; exacts [hw0 _ h, le_rfl]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, hsum]
  exact ⟨α, β, hα, hβ, hab, rfl⟩

theorem halfPlanes_eq_iInter (P : RawPolygon) :
    P.halfPlanes = ⋂ i, {x | 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) x} := by
  ext p; simp [halfPlanes]

/-- **The interior of the hull** is the set of points strictly left of every edge. -/
theorem interior_convexHull_eq (hSC : P.StrictlyConvex) (hLC : P.LocallyConvex) (h3 : 3 ≤ P.n) :
    interior (convexHull ℝ (Set.range P.vertex)) =
      {p | ∀ i, 0 < orient (P.vertex i) (P.vertex (P.next i)) p} := by
  have hV : P.VerticesLeft := fun i j => by
    by_cases h1 : j = i
    · subst h1; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
    by_cases h2 : j = P.next i
    · subst h2; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
    exact (hSC i j h1 h2).le
  rw [← halfPlanes_eq_convexHull hLC hV (by omega), halfPlanes_eq_iInter, interior_iInter_of_finite]
  ext p
  simp only [mem_iInter]
  refine forall_congr' fun i => ?_
  rw [interior_halfPlane (vertex_next_ne hLC i).symm]
  rfl

/-- **The boundary is the topological frontier of the hull.** -/
theorem onBoundary_iff_mem_frontier (hSC : P.StrictlyConvex) (hLC : P.LocallyConvex)
    (h3 : 3 ≤ P.n) (p : Point2D) :
    P.OnBoundary p ↔ p ∈ frontier (convexHull ℝ (Set.range P.vertex)) := by
  have hclosed : IsClosed (convexHull ℝ (Set.range P.vertex)) :=
    (Set.finite_range P.vertex).isClosed_convexHull ℝ
  rw [frontier, hclosed.closure_eq, interior_convexHull_eq hSC hLC h3]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨?_, fun hall => ?_⟩
    · exact segment_subset_convexHull (Set.mem_range_self i) (Set.mem_range_self (P.next i)) hi
    · have := Segment.orient_eq_zero_of_mem (P.edge i) hi
      exact absurd this (hall i).ne'
  · rintro ⟨hK, hnot⟩
    simp only [mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hV : P.VerticesLeft := fun i j => by
      by_cases h1 : j = i
      · subst h1; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
      by_cases h2 : j = P.next i
      · subst h2; rw [show orient _ _ _ = (0 : ℝ) by simp only [orient, cross, x_sub, y_sub]; ring]
      exact (hSC i j h1 h2).le
    have hge : 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) p := by
      rw [← halfPlanes_eq_convexHull hLC hV (by omega)] at hK; exact hK i
    exact ⟨i, mem_edge_of_orient_eq_zero hSC hLC hK i (le_antisymm hi hge)⟩

/-- **The open region is the interior of the hull.** -/
theorem openRegion_eq_interior (hSC : P.StrictlyConvex) (hLC : P.LocallyConvex) (h3 : 3 ≤ P.n) :
    P.openRegion = interior (convexHull ℝ (Set.range P.vertex)) := by
  have hreg := region_eq_convexHull hSC hLC h3
  ext p
  have hb := onBoundary_iff_mem_frontier hSC hLC h3 p
  have hr : p ∈ P.region ↔ p ∈ convexHull ℝ (Set.range P.vertex) := by rw [hreg]
  simp only [region, openRegion, mem_ofPred_eq] at hr ⊢
  have hclosed : IsClosed (convexHull ℝ (Set.range P.vertex)) :=
    (Set.finite_range P.vertex).isClosed_convexHull ℝ
  rw [frontier, hclosed.closure_eq] at hb
  constructor
  · rintro ⟨hnb, hw⟩
    have hK := hr.mp (Or.inr hw)
    by_contra hint
    exact hnb (hb.mpr ⟨hK, hint⟩)
  · intro hint
    have hK := interior_subset hint
    refine ⟨fun hnb => (hb.mp hnb).2 hint, ?_⟩
    rcases hr.mpr hK with h | h
    · exact absurd hint (hb.mp h).2
    · exact h

end RawPolygon

end ComputationalGeometry
