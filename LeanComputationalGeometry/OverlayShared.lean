import LeanComputationalGeometry.Overlay
import LeanComputationalGeometry.Polygon.EarClip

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

* `PolygonWithHoles.leftOf_outer`, `PolygonWithHoles.leftOf_hole`: with counterclockwise outer rings and
  clockwise holes, the region is on the left of every edge, so the same rules hold with holes
  (`leftOf_same`, `leftOf_opposite`).

The end points of the edges are not treated, nor points where two rings of one polygon touch.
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

/-- Near `p`, the set is the half-plane on the left of the line from `a` to `b`. -/
def LeftOf (A : Set Point2D) (a b p : Point2D) : Prop := ∀ᶠ q in 𝓝 p, (q ∈ A ↔ 0 ≤ orient a b q)

section LeftOf

variable {A B : Set Point2D} {a b c d p : Point2D} (hab : a ≠ b) (hp : orient a b p = 0)
  (hA : LeftOf A a b p) (hB : LeftOf B c d p) (h1 : orient a b c = 0) (h2 : orient a b d = 0)
include hab hp hA hB h1 h2

/-- **Any two sets that lie on the left of edges travelled in the same direction.** -/
theorem leftOf_same (hd : 0 < dot (b - a) (d - c)) :
    p ∈ frontier (A ∩ B) ∧ p ∈ frontier (A ∪ B) ∧ p ∉ frontier (A \ B) := by
  have hs : 0 < sqDist b a :=
    (sqDist_nonneg _ _).lt_of_ne fun h => hab ((sqDist_eq_zero _ _).mp h.symm).symm
  refine halfPlanes_same hab hp hA ?_
  filter_upwards [hB] with q h
  rw [h, ← mul_nonneg_iff_of_pos_left hs, orient_of_collinear h1 h2, mul_nonneg_iff_of_pos_left hd]

/-- **Any two sets that lie on the left of edges travelled in opposite directions.** -/
theorem leftOf_opposite (hd : dot (b - a) (d - c) < 0) :
    p ∉ frontier (A ∪ B) ∧ p ∈ frontier (A \ B) ∧ p ∈ frontier (A ∩ B) ∧
      p ∉ closure (interior (A ∩ B)) := by
  have hs : 0 < sqDist b a :=
    (sqDist_nonneg _ _).lt_of_ne fun h => hab ((sqDist_eq_zero _ _).mp h.symm).symm
  refine halfPlanes_opposite hab hp hA ?_
  filter_upwards [hB] with q h
  rw [h, ← mul_nonneg_iff_of_pos_left hs, orient_of_collinear h1 h2]
  exact ⟨fun h => by by_contra hn; nlinarith, fun h => by nlinarith⟩

end LeftOf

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

/-- Near a point inside an edge of a clockwise simple ring, the open region is what lies strictly on the
right of the edge. -/
theorem IsSimple.eventually_mem_openRegion_iff_of_isCW (hP : P.IsSimple) (hcw : P.IsCW) (i : Fin P.n)
    {p : Point2D} (hp : p ∈ openSegment ℝ (P.vertex i) (P.vertex (P.next i))) :
    ∀ᶠ q in 𝓝 p, (q ∈ P.openRegion ↔ orient (P.vertex i) (P.vertex (P.next i)) q < 0) := by
  have hvv : P.vertex i ≠ P.vertex (P.next i) := hP.edge_nondegenerate i
  obtain ⟨L, hL, hJ, -, -, hside⟩ := hP.exists_side_values
  obtain rfl : L = 0 := hL.resolve_right fun h =>
    lt_asymm hcw (hP.isCCW_iff_windsZeroOrOne.mpr (hJ.mpr h))
  obtain ⟨h, hh, hpos⟩ := ((hP.reverse.eventually_thinLeft_not_onBoundary
    (Fin.rev (P.next i) : Fin P.reverse.n)).and self_mem_nhdsWithin).exists
  filter_upwards [hside i p hp, eventually_mem_segment hvv hp,
    eventually_mem_thinLeft_reverse i hpos hvv hp] with q h1 h2 h3
  constructor
  · rintro ⟨hb, hw⟩
    by_contra hn
    rcases (not_lt.mp hn).eq_or_lt with h0 | h0
    · exact hb ⟨i, h2 h0.symm⟩
    · exact hw (h1.1 h0)
  · intro hq
    exact ⟨fun hb => hh q (h3 hq) ((onBoundary_reverse P q).mpr hb), by rw [h1.2 hq]; decide⟩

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
      p ∉ frontier (P.region \ Q.region) :=
  leftOf_same (hP.edge_nondegenerate i) (orient_eq_zero_of_mem_openSegment hp)
    (hP.eventually_mem_region_iff hPc i hp) (hQ.eventually_mem_region_iff hQc j hq) h1 h2 hd

/-- **Shared edges travelled in opposite directions**: the point goes for the union and stays for the
difference; the intersection has it only as part of a line without area. -/
theorem shared_opposite
    (hd : ComputationalGeometry.dot (P.vertex (P.next i) - P.vertex i)
      (Q.vertex (Q.next j) - Q.vertex j) < 0) :
    p ∉ frontier (P.region ∪ Q.region) ∧ p ∈ frontier (P.region \ Q.region) ∧
      p ∈ frontier (P.region ∩ Q.region) ∧ p ∉ closure (interior (P.region ∩ Q.region)) :=
  leftOf_opposite (hP.edge_nondegenerate i) (orient_eq_zero_of_mem_openSegment hp)
    (hP.eventually_mem_region_iff hPc i hp) (hQ.eventually_mem_region_iff hQc j hq) h1 h2 hd

end RawPolygon

namespace PolygonWithHoles

variable {P : PolygonWithHoles} {p : Point2D}

theorem eventually_not_mem_holes {l : List RawPolygon} (h : ∀ h ∈ l, p ∉ h.region) :
    ∀ᶠ q in 𝓝 p, ∀ h ∈ l, q ∉ h.region := by
  have hc : IsClosed (⋃ h ∈ l, h.region) :=
    l.finite_toSet.isClosed_biUnion fun h _ => h.isClosed_region
  have hn : p ∉ ⋃ h ∈ l, h.region := by simpa using h
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with q hq
  simpa using hq

/-- **With holes: the region lies on the left of the edges of a counterclockwise outer ring**, away from the
holes, -/
theorem leftOf_outer (ho : P.outer.IsSimple) (hc : P.outer.IsCCW) (i : Fin P.outer.n)
    (hp : p ∈ openSegment ℝ (P.outer.vertex i) (P.outer.vertex (P.outer.next i)))
    (hh : ∀ h ∈ P.holes, p ∉ h.region) :
    LeftOf P.region (P.outer.vertex i) (P.outer.vertex (P.outer.next i)) p := by
  filter_upwards [ho.eventually_mem_region_iff hc i hp, eventually_not_mem_holes hh] with q h1 h2
  rw [← h1]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  simp only [mem_iUnion, not_exists]
  exact fun h' hm hq => h2 h' hm (h'.openRegion_subset_region hq)

/-- **and on the left of the edges of a clockwise hole**, away from the other rings. So the rules for shared
edges, `leftOf_same` and `leftOf_opposite`, hold for the edges of holes too. -/
theorem leftOf_hole {h : RawPolygon} (hm : h ∈ P.holes) (hs : h.IsSimple) (hc : h.IsCW) (j : Fin h.n)
    (hp : p ∈ openSegment ℝ (h.vertex j) (h.vertex (h.next j))) (ho : p ∈ P.outer.openRegion)
    (hh : ∀ h' ∈ P.holes, h' ≠ h → p ∉ h'.region) :
    LeftOf P.region (h.vertex j) (h.vertex (h.next j)) p := by
  classical
  have h3 := eventually_not_mem_holes (p := p) (l := P.holes.filter (· ≠ h)) fun h' hm' => by
    rw [List.mem_filter] at hm'
    exact hh h' hm'.1 (by simpa using hm'.2)
  filter_upwards [hs.eventually_mem_openRegion_iff_of_isCW hc j hp,
    P.outer.isOpen_openRegion.mem_nhds ho, h3] with q h1 h2 h3
  rw [← not_lt, ← h1]
  constructor
  · intro hq hq'
    exact hq.2 (by simp only [mem_iUnion]; exact ⟨h, hm, hq'⟩)
  · refine fun hq => ⟨P.outer.openRegion_subset_region h2, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro h' hm' hq'
    by_cases he : h' = h
    · exact hq (he ▸ hq')
    · exact h3 h' (List.mem_filter.mpr ⟨hm', by simpa using he⟩) (h'.openRegion_subset_region hq')

end PolygonWithHoles

end ComputationalGeometry
