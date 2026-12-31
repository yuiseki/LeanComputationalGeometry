import LeanComputationalGeometry.Buffer

/-!
# Where the boundary of an overlay lies

Union, intersection, difference and complement of polygons, in any combination (`RegionExpr`). Programs
cut the edges where they cross, decide for each piece whether it stays, and join what is left. Here is why
the first two steps are right.

* `RegionExpr.frontier_toSet_subset`: **the boundary of the result lies on the edges of the input**.
* `RegionExpr.subset_or_disjoint`: **a connected piece that meets no edge lies entirely inside or entirely
  outside**, so one point decides it; `RegionExpr.subset_iff_memI` decides it with an exact test.
* `mem_frontier_inter_iff`, `mem_frontier_union_iff`, `mem_frontier_sdiff_iff`: which boundary points of
  `A` stay: for the intersection those inside `B`, for the union and the difference those outside.
* `frontier_piece_inter`, `frontier_piece_union`, `frontier_piece_sdiff`: so a connected piece of the
  boundary of `A` that does not meet the boundary of `B` stays as a whole or goes as a whole.

The result is a set of points. Two squares that share a side have that side as their intersection, which
programs drop; for edges that lie on each other see `OverlayShared.lean`. For the joining into
rings see `RingAssembly.lean`.
-/

namespace ComputationalGeometry

open Set Filter Topology

/-! ## Any sets -/

section Topological

variable {X : Type*} [TopologicalSpace X] {A B C : Set X} {p : X}

/-- A connected set that does not meet the boundary of `A` lies inside or outside. -/
theorem subset_or_disjoint_of_frontier (hC : IsPreconnected C) (h : Disjoint C (frontier A)) :
    C ⊆ A ∨ Disjoint C A := by
  have hcov : C ⊆ interior A ∪ (closure A)ᶜ := fun x hx => by
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    exact h.ne_of_mem hx ⟨hn.2, hn.1⟩ rfl
  have hd : Disjoint (interior A) (closure A)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  rcases (C ∩ interior A).eq_empty_or_nonempty with he | hne
  · refine Or.inr (disjoint_left.mpr fun x hx hxA => ?_)
    rcases hcov hx with hi | ho
    · exact (he ▸ ⟨hx, hi⟩ : x ∈ (∅ : Set X))
    · exact ho (subset_closure hxA)
  · exact Or.inl ((hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hd
      hcov hne).trans interior_subset)

/-- The boundary at a point depends only on the set near the point. -/
theorem mem_frontier_congr (h : ∀ᶠ x in 𝓝 p, (x ∈ A ↔ x ∈ B)) :
    p ∈ frontier A ↔ p ∈ frontier B := by
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently]
  exact and_congr (frequently_congr h) (frequently_congr (h.mono fun x hx => not_congr hx))

/-- Away from its boundary, a set is everything or nothing nearby. -/
theorem eventually_of_not_mem_frontier (h : p ∉ frontier B) :
    (p ∈ B ∧ ∀ᶠ x in 𝓝 p, x ∈ B) ∨ (p ∉ B ∧ ∀ᶠ x in 𝓝 p, x ∉ B) := by
  by_cases hi : p ∈ interior B
  · exact Or.inl ⟨interior_subset hi, mem_interior_iff_mem_nhds.mp hi⟩
  · have hc : p ∉ closure B := fun hc => h ⟨hc, hi⟩
    exact Or.inr ⟨fun hp => hc (subset_closure hp),
      mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hc)
        fun x hx hxB => hx (subset_closure hxB)⟩

/-- **Of the boundary of `A`, the intersection keeps what is inside `B`.** -/
theorem mem_frontier_inter_iff (hA : p ∈ frontier A) (hB : p ∉ frontier B) :
    p ∈ frontier (A ∩ B) ↔ p ∈ B := by
  rcases eventually_of_not_mem_frontier hB with ⟨hp, h⟩ | ⟨hp, h⟩
  · rw [mem_frontier_congr (A := A ∩ B) (B := A) (h.mono fun x hx => and_iff_left hx)]
    exact iff_of_true hA hp
  · rw [mem_frontier_congr (A := A ∩ B) (B := ∅)
      (h.mono fun x hx => iff_of_false (fun h => hx h.2) (notMem_empty x))]
    simp [hp]

/-- **The union keeps what is outside `B`.** -/
theorem mem_frontier_union_iff (hA : p ∈ frontier A) (hB : p ∉ frontier B) :
    p ∈ frontier (A ∪ B) ↔ p ∉ B := by
  rw [← frontier_compl, compl_union, mem_frontier_inter_iff (by rwa [frontier_compl])
    (by rwa [frontier_compl]), mem_compl_iff]

/-- **So does the difference.** -/
theorem mem_frontier_sdiff_iff (hA : p ∈ frontier A) (hB : p ∉ frontier B) :
    p ∈ frontier (A \ B) ↔ p ∉ B := by
  rw [sdiff_eq, mem_frontier_inter_iff hA (by rwa [frontier_compl]), mem_compl_iff]

variable (hC : IsPreconnected C) (hA : C ⊆ frontier A) (hB : Disjoint C (frontier B)) (hp : p ∈ C)
include hC hA hB hp

/-- **A piece of the boundary of `A` that does not meet that of `B` is decided by one of its points**: for
the intersection, -/
theorem frontier_piece_inter :
    (p ∈ B → C ⊆ frontier (A ∩ B)) ∧ (p ∉ B → Disjoint C (frontier (A ∩ B))) := by
  have hiff : ∀ x ∈ C, (x ∈ frontier (A ∩ B) ↔ x ∈ B) := fun x hx =>
    mem_frontier_inter_iff (hA hx) (disjoint_left.mp hB hx)
  rcases subset_or_disjoint_of_frontier hC hB with h | h
  · exact ⟨fun _ x hx => (hiff x hx).mpr (h hx), fun hn => absurd (h hp) hn⟩
  · exact ⟨fun hn => absurd hn (disjoint_left.mp h hp),
      fun _ => disjoint_left.mpr fun x hx hf => disjoint_left.mp h hx ((hiff x hx).mp hf)⟩

/-- for the union, -/
theorem frontier_piece_union :
    (p ∉ B → C ⊆ frontier (A ∪ B)) ∧ (p ∈ B → Disjoint C (frontier (A ∪ B))) := by
  have h := frontier_piece_inter (A := Aᶜ) (B := Bᶜ) hC (by rwa [frontier_compl])
    (by rwa [frontier_compl]) hp
  rw [← compl_union, frontier_compl] at h
  exact ⟨h.1, fun hn => h.2 (not_not.mpr hn)⟩

/-- and for the difference. -/
theorem frontier_piece_sdiff :
    (p ∉ B → C ⊆ frontier (A \ B)) ∧ (p ∈ B → Disjoint C (frontier (A \ B))) := by
  have h := frontier_piece_inter (B := Bᶜ) hC hA (by rwa [frontier_compl]) hp
  exact ⟨h.1, fun hn => h.2 (not_not.mpr hn)⟩

end Topological

/-! ## Polygons -/

/-- The boundary of a finite union of polygons with holes lies on their rings. -/
theorem PolygonalDomain.frontier_region_subset (D : PolygonalDomain) :
    frontier (PolygonalDomain.region D) ⊆
      ⋃ P ∈ D, ({p | P.outer.OnBoundary p} ∪ ⋃ h ∈ P.holes, {p | h.OnBoundary p}) := by
  induction D with
  | nil => simp [PolygonalDomain.region]
  | cons P D ih =>
    have e : PolygonalDomain.region (P :: D) = P.region ∪ PolygonalDomain.region D := by
      ext p; simp [PolygonalDomain.region]
    rw [e]
    intro p hp
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
    rcases frontier_union_subset _ _ hp with h | h
    · exact Or.inl (P.frontier_region_subset h.1)
    · exact Or.inr (ih h.2)

namespace RegionExpr

/-- All rings of the input. -/
def rings : RegionExpr → List (List IPoint)
  | domain D => D.flatMap fun P => P.outer :: P.holes
  | union e f => e.rings ++ f.rings
  | inter e f => e.rings ++ f.rings
  | diff e f => e.rings ++ f.rings
  | compl e => e.rings

/-- The points on the edges of the input. -/
def onEdges (e : RegionExpr) : Set Point2D := {p | ∃ r ∈ e.rings, (toRawPolygon r).OnBoundary p}

/-- **The boundary of the result lies on the edges of the input.** -/
theorem frontier_toSet_subset : ∀ e : RegionExpr, frontier e.toSet ⊆ e.onEdges
  | domain D => fun p hp => by
    have h := PolygonalDomain.frontier_region_subset _ hp
    simp only [mem_iUnion, List.mem_map, exists_prop] at h
    obtain ⟨_, ⟨P, hP, rfl⟩, h | h⟩ := h
    · exact ⟨P.outer, List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_self⟩, h⟩
    · simp only [mem_iUnion, IPolygonWithHoles.toPolygon, List.mem_map, exists_prop] at h
      obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := h
      exact ⟨r, List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_of_mem _ hr⟩, h⟩
  | union e f => fun p hp => by
    rcases frontier_union_subset _ _ hp with h | h
    · obtain ⟨r, hr, h⟩ := frontier_toSet_subset e h.1
      exact ⟨r, List.mem_append_left _ hr, h⟩
    · obtain ⟨r, hr, h⟩ := frontier_toSet_subset f h.2
      exact ⟨r, List.mem_append_right _ hr, h⟩
  | inter e f => fun p hp => by
    rcases frontier_inter_subset _ _ hp with h | h
    · obtain ⟨r, hr, h⟩ := frontier_toSet_subset e h.1
      exact ⟨r, List.mem_append_left _ hr, h⟩
    · obtain ⟨r, hr, h⟩ := frontier_toSet_subset f h.2
      exact ⟨r, List.mem_append_right _ hr, h⟩
  | diff e f => fun p hp => by
    rcases frontier_inter_subset _ _ hp with h | h
    · obtain ⟨r, hr, h⟩ := frontier_toSet_subset e h.1
      exact ⟨r, List.mem_append_left _ hr, h⟩
    · obtain ⟨r, hr, h⟩ := frontier_toSet_subset f (frontier_compl f.toSet ▸ h.2)
      exact ⟨r, List.mem_append_right _ hr, h⟩
  | compl e => fun p hp => frontier_toSet_subset e (frontier_compl e.toSet ▸ hp)

variable (e : RegionExpr) {C : Set Point2D}

/-- **A connected piece that meets no edge lies entirely inside or entirely outside.** -/
theorem subset_or_disjoint (hC : IsPreconnected C) (h : Disjoint C e.onEdges) :
    C ⊆ e.toSet ∨ Disjoint C e.toSet :=
  subset_or_disjoint_of_frontier hC (h.mono_right e.frontier_toSet_subset)

/-- **One point of the piece decides, with the exact test.** -/
theorem subset_iff_memI (hC : IsPreconnected C) (h : Disjoint C e.onEdges) {p : IPoint}
    (hp : p.toPoint2D ∈ C) : C ⊆ e.toSet ↔ e.memI p = true := by
  rw [memI_iff]
  exact ⟨fun hs => hs hp, fun hm => (e.subset_or_disjoint hC h).resolve_right
    fun hd => disjoint_left.mp hd hp hm⟩

end RegionExpr

end ComputationalGeometry
