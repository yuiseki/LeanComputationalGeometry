import LeanComputationalGeometry.OverlayRings
import LeanComputationalGeometry.OverlayShared

/-!
# Example: the edges of a simple polygon meet the conditions

The conditions of `exists_rings_of_boundary` hold for every counterclockwise simple polygon with its own
edges.
-/

namespace ComputationalGeometry.Examples

open Point2D Set Filter Topology

variable {P : RawPolygon}

theorem left_not_mem_openSegment {a b : Point2D} (h : a ≠ b) : a ∉ openSegment ℝ a b :=
  fun ha => h (left_mem_openSegment_iff.mp ha)

theorem right_not_mem_openSegment {a b : Point2D} (h : a ≠ b) : b ∉ openSegment ℝ a b :=
  fun hb => h (right_mem_openSegment_iff.mp hb)

theorem adjacent_eq (hP : P.IsSimple) {i j : Fin P.n} (h : P.next i = j) {p : Point2D}
    (h1 : p ∈ segment ℝ (P.vertex i) (P.vertex (P.next i)))
    (h2 : p ∈ segment ℝ (P.vertex j) (P.vertex (P.next j))) : p = P.vertex j := by
  subst h
  have : p ∈ (P.edge i).toSet ∩ (P.edge (P.next i)).toSet := ⟨h1, h2⟩
  rw [hP.adjacent_inter i] at this
  exact this

theorem vertex_not_mem_openSegment (hP : P.IsSimple) (i j : Fin P.n) :
    P.vertex i ∉ openSegment ℝ (P.vertex j) (P.vertex (P.next j)) := by
  have hn : ∀ k, P.vertex k ≠ P.vertex (P.next k) := hP.edge_nondegenerate
  intro h
  have hs := openSegment_subset_segment ℝ _ _ h
  by_cases hij : j = i
  · subst hij; exact left_not_mem_openSegment (hn j) h
  by_cases h1 : P.next j = i
  · subst h1; exact right_not_mem_openSegment (hn j) h
  by_cases h2 : P.next i = j
  · have := adjacent_eq hP h2 (left_mem_segment ℝ _ _) hs
    rw [← h2] at this; exact hn i this
  · exact (hP.nonadjacent_disjoint j i hij h1 h2).ne_of_mem hs (left_mem_segment ℝ _ _) rfl

theorem edges_disjoint (hP : P.IsSimple) (i j : Fin P.n) (hij : i ≠ j) :
    Disjoint (openSegment ℝ (P.vertex i) (P.vertex (P.next i)))
      (openSegment ℝ (P.vertex j) (P.vertex (P.next j))) := by
  refine disjoint_left.mpr fun p h1 h2 => ?_
  have s1 := openSegment_subset_segment ℝ _ _ h1
  have s2 := openSegment_subset_segment ℝ _ _ h2
  by_cases h : P.next i = j
  · exact vertex_not_mem_openSegment hP j j (adjacent_eq hP h s1 s2 ▸ h2)
  by_cases h' : P.next j = i
  · exact vertex_not_mem_openSegment hP i i (adjacent_eq hP h' s2 s1 ▸ h1)
  · exact (hP.nonadjacent_disjoint i j hij h h').ne_of_mem s1 s2 rfl

/-- The theorem applies to every counterclockwise simple polygon. -/
theorem simple_polygon_rings (hP : P.IsSimple) (hccw : P.IsCCW) : ∃ Ps : List RawPolygon,
    ∀ (M : Type) [AddCommMonoid M] (f : Point2D → Point2D → M),
      ∑ i, f (P.vertex i) (P.vertex (P.next i)) =
        (Ps.map fun Q => ∑ i, f (Q.vertex i) (Q.vertex (Q.next i))).sum :=
  exists_rings_of_boundary (R := P.region) (src := P.vertex) (tgt := fun i => P.vertex (P.next i))
    hP.edge_nondegenerate (edges_disjoint hP)
    (fun i j => ⟨vertex_not_mem_openSegment hP i j, vertex_not_mem_openSegment hP (P.next i) j⟩)
    (fun _ hp => P.frontier_region_subset hp)
    fun i _ hp => (hP.eventually_mem_region_iff hccw i hp).mono fun _ hq =>
      ⟨fun h => hq.mpr h.le, fun h hm => (hq.mp hm).not_gt h⟩

end ComputationalGeometry.Examples
