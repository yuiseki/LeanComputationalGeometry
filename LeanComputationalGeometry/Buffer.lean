import Mathlib.Analysis.Normed.Affine.Convex
import LeanComputationalGeometry.SegmentDistance
import LeanComputationalGeometry.Polygon.Holes

/-!
# The buffer of a region

`buffer r S` is the set of points at distance at most `r` from a point of `S`.

* `buffer_iUnion`, `buffer_buffer`: the buffer of a union is the union of the buffers, and two buffers
  in a row are one buffer by the sum of the distances.
* `mem_buffer_segment`: a point is in the buffer of a segment when the squared distance to the segment
  is at most `r²`.
* `buffer_eq_union_frontier`: **a closed set grows only from its boundary**.
* `RawPolygon.mem_buffer_region`, `PolygonWithHoles.mem_buffer_region`: so **the buffer of a polygon is
  the polygon together with the buffers of its edges**, holes included. This is why programs can build a
  buffer as a union of simple shapes.

The ring may cross itself; the region is that of the nonzero winding rule. Programs replace the round
parts of a buffer by polygons; for that error see `BufferArc.lean`. For negative distances see
`BufferNegative.lean`.
-/

namespace ComputationalGeometry

open Point2D Set

/-- The points at distance at most `r` from a point of `S`. -/
def buffer (r : ℝ) (S : Set Point2D) : Set Point2D := {p | ∃ q ∈ S, dist p q ≤ r}

theorem subset_buffer {r : ℝ} (hr : 0 ≤ r) (S : Set Point2D) : S ⊆ buffer r S :=
  fun p hp => ⟨p, hp, by simpa using hr⟩

theorem buffer_mono {r s : ℝ} {S T : Set Point2D} (hrs : r ≤ s) (h : S ⊆ T) :
    buffer r S ⊆ buffer s T := fun _ ⟨q, hq, hd⟩ => ⟨q, h hq, hd.trans hrs⟩

theorem buffer_zero (S : Set Point2D) : buffer 0 S = S :=
  Subset.antisymm (fun p ⟨q, hq, hd⟩ => by rwa [dist_le_zero.mp hd]) (subset_buffer le_rfl S)

theorem buffer_union (r : ℝ) (S T : Set Point2D) : buffer r (S ∪ T) = buffer r S ∪ buffer r T := by
  ext p; simp only [buffer, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- **The buffer of a union is the union of the buffers.** -/
theorem buffer_iUnion {ι : Sort*} (r : ℝ) (S : ι → Set Point2D) :
    buffer r (⋃ i, S i) = ⋃ i, buffer r (S i) := by
  ext p; simp only [buffer, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨q, ⟨i, hq⟩, h⟩ => ⟨i, q, hq, h⟩, fun ⟨i, q, hq, h⟩ => ⟨q, ⟨i, hq⟩, h⟩⟩

/-- **Two buffers in a row are one buffer by the sum of the distances.** -/
theorem buffer_buffer {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (S : Set Point2D) :
    buffer r (buffer s S) = buffer (r + s) S := by
  ext p
  constructor
  · rintro ⟨q, ⟨x, hx, hqx⟩, hpq⟩
    exact ⟨x, hx, (dist_triangle p q x).trans (add_le_add hpq hqx)⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨q, h1, h2⟩ := exists_dist_le_le hr hs (h.trans_eq (add_comm r s))
    exact ⟨q, ⟨x, hx, h2⟩, h1⟩

/-- For a closed set this is Mathlib's closed thickening. -/
theorem buffer_eq_cthickening {r : ℝ} (hr : 0 ≤ r) {S : Set Point2D} (hS : IsClosed S) :
    buffer r S = Metric.cthickening r S := by
  rw [hS.cthickening_eq_biUnion_closedBall hr]
  ext p; simp [buffer]

theorem isClosed_buffer {r : ℝ} (hr : 0 ≤ r) {S : Set Point2D} (hS : IsClosed S) :
    IsClosed (buffer r S) := buffer_eq_cthickening hr hS ▸ Metric.isClosed_cthickening

/-- **The buffer of a convex region is convex.** -/
theorem convex_buffer {r : ℝ} (hr : 0 ≤ r) {S : Set Point2D} (hS : IsClosed S) (hc : Convex ℝ S) :
    Convex ℝ (buffer r S) := buffer_eq_cthickening hr hS ▸ hc.cthickening r

/-- **The buffer of a segment, decided by the squared distance.** -/
theorem mem_buffer_segment {r : ℝ} (hr : 0 ≤ r) (a b p : Point2D) :
    p ∈ buffer r (segment ℝ a b) ↔ segSqDist a b p ≤ r ^ 2 := by
  rw [segSqDist, ← dist_sq_eq_sqDist, sq_le_sq₀ dist_nonneg hr]
  exact ⟨fun ⟨_, hq, h⟩ => (dist_closestOnSeg_le a b p hq).trans h,
    fun h => ⟨_, closestOnSeg_mem a b p, h⟩⟩

/-- **A closed set grows only from its boundary.** -/
theorem buffer_eq_union_frontier {r : ℝ} (hr : 0 ≤ r) {S : Set Point2D} (hS : IsClosed S) :
    buffer r S = S ∪ buffer r (frontier S) := by
  refine Subset.antisymm ?_ (union_subset (subset_buffer hr S)
    (buffer_mono le_rfl hS.frontier_subset))
  rintro p ⟨q, hq, hd⟩
  by_cases hp : p ∈ S
  · exact Or.inl hp
  obtain ⟨x, hx, hxf⟩ : (segment ℝ p q ∩ frontier S).Nonempty := by
    by_contra hne
    have hd : ∀ x ∈ segment ℝ p q, x ∈ S → x ∈ interior S := fun x hx hxS => by
      by_contra hi
      exact hne ⟨x, hx, subset_closure hxS, hi⟩
    obtain ⟨x, _, h1, h2⟩ := (convex_segment p q).isPreconnected (interior S) Sᶜ isOpen_interior
      hS.isOpen_compl (fun x hx => (em (x ∈ S)).imp (hd x hx) id)
      ⟨q, right_mem_segment ℝ p q, hd q (right_mem_segment ℝ p q) hq⟩ ⟨p, left_mem_segment ℝ p q, hp⟩
    exact h2 (interior_subset h1)
  have := dist_add_dist_of_mem_segment hx
  exact Or.inr ⟨x, hxf, by linarith [dist_nonneg (x := x) (y := q)]⟩

namespace RawPolygon

variable (P : RawPolygon)

theorem frontier_region_subset : frontier P.region ⊆ {p | P.OnBoundary p} := by
  rintro p ⟨hc, hi⟩
  rw [P.isClosed_region.closure_eq] at hc
  exact (P.mem_region_iff.mp hc).resolve_right fun h =>
    hi (interior_maximal P.openRegion_subset_region P.isOpen_openRegion h)

theorem mem_buffer_boundary {r : ℝ} (hr : 0 ≤ r) (p : Point2D) :
    p ∈ buffer r {q | P.OnBoundary q} ↔
      ∃ i, segSqDist (P.vertex i) (P.vertex (P.next i)) p ≤ r ^ 2 := by
  have e : {q | P.OnBoundary q} = ⋃ i, segment ℝ (P.vertex i) (P.vertex (P.next i)) := by
    ext q; simp only [mem_iUnion]; rfl
  rw [e, buffer_iUnion, mem_iUnion]
  exact exists_congr fun i => mem_buffer_segment hr _ _ p

/-- **The buffer of a polygon is the polygon together with the buffers of its edges.** -/
theorem mem_buffer_region {r : ℝ} (hr : 0 ≤ r) (p : Point2D) :
    p ∈ buffer r P.region ↔
      p ∈ P.region ∨ ∃ i, segSqDist (P.vertex i) (P.vertex (P.next i)) p ≤ r ^ 2 := by
  rw [← P.mem_buffer_boundary hr]
  constructor
  · rw [buffer_eq_union_frontier hr P.isClosed_region]
    exact Or.imp_right fun h => buffer_mono le_rfl P.frontier_region_subset h
  · exact fun h => h.elim (fun h => subset_buffer hr _ h)
      fun h => buffer_mono le_rfl P.onBoundary_subset_region h

end RawPolygon

namespace PolygonWithHoles

variable (P : PolygonWithHoles)

theorem frontier_region_subset :
    frontier P.region ⊆ {p | P.outer.OnBoundary p} ∪ ⋃ h ∈ P.holes, {p | h.OnBoundary p} := by
  rintro p ⟨hc, hi⟩
  rw [P.isClosed_region.closure_eq] at hc
  by_contra hb
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hb
  refine hi (interior_maximal P.openRegion_subset_region P.isOpen_openRegion
    ⟨(P.outer.mem_region_iff.mp hc.1).resolve_left hb.1, fun hh => hc.2 ?_⟩)
  simp only [mem_iUnion] at hh ⊢
  obtain ⟨h, hm, hp⟩ := hh
  exact ⟨h, hm, (h.mem_region_iff.mp hp).resolve_left (hb.2 h hm)⟩

/-- **With holes: the buffers of the edges of all rings.** That the rings belong to the region is
assumed here, not derived from `Valid`. -/
theorem mem_buffer_region {r : ℝ} (hr : 0 ≤ r)
    (ho : {p | P.outer.OnBoundary p} ⊆ P.region) (hh : ∀ h ∈ P.holes, {p | h.OnBoundary p} ⊆ P.region)
    (p : Point2D) :
    p ∈ buffer r P.region ↔ p ∈ P.region ∨
      (∃ i, segSqDist (P.outer.vertex i) (P.outer.vertex (P.outer.next i)) p ≤ r ^ 2) ∨
      ∃ h ∈ P.holes, ∃ i, segSqDist (h.vertex i) (h.vertex (h.next i)) p ≤ r ^ 2 := by
  constructor
  · rw [buffer_eq_union_frontier hr P.isClosed_region]
    refine Or.imp_right fun h => ?_
    have h' := buffer_mono le_rfl P.frontier_region_subset h
    simp only [buffer_union, buffer_iUnion, mem_union, mem_iUnion] at h'
    refine h'.imp (P.outer.mem_buffer_boundary hr p).mp ?_
    rintro ⟨h, hm, hp⟩
    exact ⟨h, hm, (h.mem_buffer_boundary hr p).mp hp⟩
  · rintro (h | h | ⟨h, hm, hp⟩)
    · exact subset_buffer hr _ h
    · exact buffer_mono le_rfl ho ((P.outer.mem_buffer_boundary hr p).mpr h)
    · exact buffer_mono le_rfl (hh h hm) ((h.mem_buffer_boundary hr p).mpr hp)

end PolygonWithHoles

end ComputationalGeometry
