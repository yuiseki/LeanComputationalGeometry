import LeanComputationalGeometry.Overlay
import LeanComputationalGeometry.Polygon.Jordan

/-!
# Overlays of polygons that share a piece of an edge

Neighbouring areas on a map share their boundary. `Overlay.lean` decides what stays of an edge away from
the other polygon's boundary; here is the case of two edges that lie on each other. Both polygons are
simple and counterclockwise, so each has its interior on the left of its edges.

* `RawPolygon.IsSimple.eventually_mem_region_iff`: near a point inside an edge, the polygon is the half-plane
  on the left of the edge.
* **Edges travelled in the same direction** (`shared_same`): the point stays on the boundary of the
  intersection and of the union, and leaves that of the difference.
* **Edges travelled in opposite directions** (`shared_opposite`): the point leaves the boundary of the union
  and stays on that of the difference. The intersection has it on its boundary, but only as part of a line
  without area: it is not in the closure of the intersection's interior, which is what programs keep.

The end points of the edges and polygons with holes are not treated.
-/

namespace ComputationalGeometry

open Point2D Set Filter Topology

/-- A point is on the boundary when points of the set and points outside it are arbitrarily near. -/
theorem mem_frontier_iff_frequently {A : Set Point2D} {p : Point2D} :
    p ∈ frontier A ↔ (∃ᶠ q in 𝓝 p, q ∈ A) ∧ ∃ᶠ q in 𝓝 p, q ∉ A := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
    mem_closure_iff_frequently]
  rfl

/-- On both sides of a line there are points arbitrarily near to each of its points. -/
theorem frequently_orient {a b p : Point2D} (hab : a ≠ b) (hp : orient a b p = 0) :
    (∃ᶠ q in 𝓝 p, 0 < orient a b q) ∧ ∃ᶠ q in 𝓝 p, orient a b q < 0 := by
  have hd : 0 < sqDist b a :=
    (sqDist_nonneg b a).lt_of_ne fun h => hab ((sqDist_eq_zero b a).mp h.symm).symm
  let g : ℝ → Point2D := fun t => p + t • mk (-(b.y - a.y)) (b.x - a.x)
  have hg : Tendsto g (𝓝 0) (𝓝 p) := by
    have : Continuous g := by fun_prop
    simpa [g] using this.tendsto 0
  have ho : ∀ t, orient a b (g t) = t * sqDist b a := fun t => by
    rw [orient_def] at hp
    simp only [g, orient_def, sqDist, x_add, y_add, x_smul, y_smul, x_mk, y_mk]
    linear_combination hp
  constructor
  · refine (hg.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ho]; exact mul_pos ht hd
  · refine (hg.mono_left (nhdsWithin_le_nhds (s := Iio 0))).frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ho]; exact mul_neg_of_neg_of_pos ht hd

/-! ## Half-planes -/

section HalfPlanes

variable {A B : Set Point2D} {a b p : Point2D} (hab : a ≠ b) (hp : orient a b p = 0)
  (hA : ∀ᶠ q in 𝓝 p, (q ∈ A ↔ 0 ≤ orient a b q))
include hab hp hA

/-- Both sets on the same side of the line. -/
theorem halfPlanes_same (hB : ∀ᶠ q in 𝓝 p, (q ∈ B ↔ 0 ≤ orient a b q)) :
    p ∈ frontier (A ∩ B) ∧ p ∈ frontier (A ∪ B) ∧ p ∉ frontier (A \ B) := by
  obtain ⟨h1, h2⟩ := frequently_orient hab hp
  simp only [mem_frontier_iff_frequently]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => ?_⟩
  · exact (h1.and_eventually (hA.and hB)).mono fun q ⟨h, h3, h4⟩ => ⟨h3.mpr h.le, h4.mpr h.le⟩
  · exact (h2.and_eventually hA).mono fun q ⟨h, h3⟩ hq => (h3.mp hq.1).not_gt h
  · exact (h1.and_eventually hA).mono fun q ⟨h, h3⟩ => Or.inl (h3.mpr h.le)
  · exact (h2.and_eventually (hA.and hB)).mono fun q ⟨h, h3, h4⟩ hq =>
      hq.elim (fun hq => (h3.mp hq).not_gt h) fun hq => (h4.mp hq).not_gt h
  · obtain ⟨q, hq, h3, h4⟩ := (h.1.and_eventually (hA.and hB)).exists
    exact hq.2 (h4.mpr (h3.mp hq.1))

/-- The sets on opposite sides of the line. -/
theorem halfPlanes_opposite (hB : ∀ᶠ q in 𝓝 p, (q ∈ B ↔ orient a b q ≤ 0)) :
    p ∉ frontier (A ∪ B) ∧ p ∈ frontier (A \ B) ∧ p ∈ frontier (A ∩ B) ∧
      p ∉ closure (interior (A ∩ B)) := by
  obtain ⟨h1, h2⟩ := frequently_orient hab hp
  simp only [mem_frontier_iff_frequently]
  refine ⟨fun h => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨q, hq, h3, h4⟩ := (h.2.and_eventually (hA.and hB)).exists
    exact hq ((le_total 0 (orient a b q)).imp h3.mpr h4.mpr)
  · exact (h1.and_eventually (hA.and hB)).mono fun q ⟨h, h3, h4⟩ =>
      ⟨h3.mpr h.le, fun hq => (h4.mp hq).not_gt h⟩
  · exact (h2.and_eventually hA).mono fun q ⟨h, h3⟩ hq => (h3.mp hq.1).not_gt h
  · have hpp : p ∈ A ∩ B := ⟨hA.self_of_nhds.mpr hp.ge, hB.self_of_nhds.mpr hp.le⟩
    exact mem_closure_iff_frequently.mp (subset_closure hpp)
  · exact (h2.and_eventually hA).mono fun q ⟨h, h3⟩ hq => (h3.mp hq.1).not_gt h
  · -- a point of the interior near `p` would be on the line, with a whole neighbourhood
    obtain ⟨q, hq, h3⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
      (hA.and hB).eventually_nhds).exists
    have h4 : ∀ᶠ x in 𝓝 q, orient a b x = 0 := by
      filter_upwards [h3, isOpen_interior.mem_nhds hq] with x hx hxi
      have := interior_subset hxi
      exact le_antisymm (hx.2.mp this.2) (hx.1.mp this.1)
    obtain ⟨x, hx, hx0⟩ := ((frequently_orient hab h4.self_of_nhds).1.and_eventually h4).exists
    exact hx.ne' hx0

end HalfPlanes

/-! ## Polygons -/

/-- Near a point inside a segment, the points of its line belong to the segment. -/
theorem eventually_mem_segment {a b p : Point2D} (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b) :
    ∀ᶠ q in 𝓝 p, orient a b q = 0 → q ∈ segment ℝ a b := by
  have hd : sqDist b a ≠ 0 := fun h => hab ((sqDist_eq_zero b a).mp h).symm
  have hc : Continuous fun q => projParam a b q := by
    unfold projParam dot; fun_prop
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  have h0 : projParam a b (s • a + t • b) = t := by
    obtain rfl : s = 1 - t := by linarith
    rw [projParam, div_eq_iff hd]
    simp only [dot, sqDist, x_sub, y_sub, x_add, y_add, x_smul, y_smul]; ring
  have h1 := hc.continuousAt.eventually_mem (Ioo_mem_nhds (a := (0 : ℝ)) (b := 1)
    (h0.symm ▸ ht) (h0.symm ▸ (by linarith)))
  filter_upwards [h1] with q hq ho
  refine ⟨1 - projParam a b q, projParam a b q, by linarith [hq.2], hq.1.le, by ring, ?_⟩
  rw [orient_def] at ho
  have hq' : projParam a b q * sqDist b a = dot (q - a) (b - a) := by rw [projParam]; field_simp
  simp only [dot, sqDist, x_sub, y_sub] at hq' hd
  apply Point2D.ext <;> simp only [x_add, y_add, x_smul, y_smul] <;> apply mul_right_cancel₀ hd
  · linear_combination (b.x - a.x) * hq' + (b.y - a.y) * ho
  · linear_combination (b.y - a.y) * hq' - (b.x - a.x) * ho

/-- For two segments on one line, the orientations differ by a factor with the sign of their directions. -/
theorem orient_of_collinear {a b c d : Point2D} (hc : orient a b c = 0) (hd : orient a b d = 0)
    (q : Point2D) : sqDist b a * orient c d q = dot (b - a) (d - c) * orient a b q := by
  simp only [orient_def, sqDist, dot, x_sub, y_sub] at *
  linear_combination
    (-((b.x - a.x) * (q.x - c.x) + (b.y - a.y) * (q.y - c.y))) * (hd - hc) -
      ((b.x - a.x) * (d.x - c.x) + (b.y - a.y) * (d.y - c.y)) * hc

theorem orient_eq_zero_of_mem_openSegment {a b p : Point2D} (hp : p ∈ openSegment ℝ a b) :
    orient a b p = 0 := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hp
  obtain rfl : s = 1 - t := by linarith
  simp only [orient_def, x_add, y_add, x_smul, y_smul]; ring

namespace RawPolygon

variable {P Q : RawPolygon}

/-- **Near a point inside an edge, a counterclockwise simple polygon is the half-plane on the left of the
edge.** -/
theorem IsSimple.eventually_mem_region_iff (hP : P.IsSimple) (hccw : P.IsCCW) (i : Fin P.n) {p : Point2D}
    (hp : p ∈ openSegment ℝ (P.vertex i) (P.vertex (P.next i))) :
    ∀ᶠ q in 𝓝 p, (q ∈ P.region ↔ 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) q) := by
  have hvv : P.vertex i ≠ P.vertex (P.next i) := hP.edge_nondegenerate i
  obtain ⟨L, -, hJ, -, -, hside⟩ := hP.exists_side_values
  obtain rfl : L = 1 := hJ.mp (hP.windsZeroOrOne_of_isCCW hccw)
  obtain ⟨h, hh, hpos⟩ := ((hP.reverse.eventually_thinLeft_not_onBoundary
    (Fin.rev (P.next i) : Fin P.reverse.n)).and self_mem_nhdsWithin).exists
  filter_upwards [hside i p hp, eventually_mem_segment hvv hp,
    eventually_mem_thinLeft_reverse i hpos hvv hp] with q h1 h2 h3
  constructor
  · intro hq
    by_contra hn
    rw [not_le] at hn
    rcases hq with hb | hw
    · exact hh q (h3 hn) ((onBoundary_reverse P q).mpr hb)
    · exact hw (by rw [h1.2 hn]; rfl)
  · intro hq
    rcases hq.eq_or_lt with h0 | h0
    · exact Or.inl ⟨i, h2 h0.symm⟩
    · exact Or.inr (by rw [h1.1 h0]; exact one_ne_zero)

variable (hP : P.IsSimple) (hPc : P.IsCCW) (hQ : Q.IsSimple) (hQc : Q.IsCCW)
  {i : Fin P.n} {j : Fin Q.n} {p : Point2D}
  (hp : p ∈ openSegment ℝ (P.vertex i) (P.vertex (P.next i)))
  (hq : p ∈ openSegment ℝ (Q.vertex j) (Q.vertex (Q.next j)))
  (h1 : orient (P.vertex i) (P.vertex (P.next i)) (Q.vertex j) = 0)
  (h2 : orient (P.vertex i) (P.vertex (P.next i)) (Q.vertex (Q.next j)) = 0)
include hP hPc hQ hQc hp hq h1 h2

/-- **Shared edges travelled in the same direction**: the point stays for the intersection and the union,
and goes for the difference. -/
theorem shared_same
    (hd : 0 < ComputationalGeometry.dot (P.vertex (P.next i) - P.vertex i)
      (Q.vertex (Q.next j) - Q.vertex j)) :
    p ∈ frontier (P.region ∩ Q.region) ∧ p ∈ frontier (P.region ∪ Q.region) ∧
      p ∉ frontier (P.region \ Q.region) := by
  have hvv : P.vertex i ≠ P.vertex (P.next i) := hP.edge_nondegenerate i
  have hs : 0 < sqDist (P.vertex (P.next i)) (P.vertex i) :=
    (sqDist_nonneg _ _).lt_of_ne fun h => hvv ((sqDist_eq_zero _ _).mp h.symm).symm
  refine halfPlanes_same hvv (orient_eq_zero_of_mem_openSegment hp)
    (hP.eventually_mem_region_iff hPc i hp) ?_
  filter_upwards [hQ.eventually_mem_region_iff hQc j hq] with q h
  rw [h, ← mul_nonneg_iff_of_pos_left hs, orient_of_collinear h1 h2, mul_nonneg_iff_of_pos_left hd]

/-- **Shared edges travelled in opposite directions**: the point goes for the union and stays for the
difference; the intersection has it only as part of a line without area. -/
theorem shared_opposite
    (hd : ComputationalGeometry.dot (P.vertex (P.next i) - P.vertex i)
      (Q.vertex (Q.next j) - Q.vertex j) < 0) :
    p ∉ frontier (P.region ∪ Q.region) ∧ p ∈ frontier (P.region \ Q.region) ∧
      p ∈ frontier (P.region ∩ Q.region) ∧ p ∉ closure (interior (P.region ∩ Q.region)) := by
  have hvv : P.vertex i ≠ P.vertex (P.next i) := hP.edge_nondegenerate i
  have hs : 0 < sqDist (P.vertex (P.next i)) (P.vertex i) :=
    (sqDist_nonneg _ _).lt_of_ne fun h => hvv ((sqDist_eq_zero _ _).mp h.symm).symm
  refine halfPlanes_opposite hvv (orient_eq_zero_of_mem_openSegment hp)
    (hP.eventually_mem_region_iff hPc i hp) ?_
  filter_upwards [hQ.eventually_mem_region_iff hQc j hq] with q h
  rw [h, ← mul_nonneg_iff_of_pos_left hs, orient_of_collinear h1 h2]
  exact ⟨fun h => by by_contra hn; nlinarith, fun h => by nlinarith⟩

end RawPolygon

end ComputationalGeometry
