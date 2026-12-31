import LeanComputationalGeometry.Overlay

/-!
# Examples: one point decides a piece of an edge

The square `[0, 4] × [0, 4]` and the rectangle `[2, 6] × [1, 3]`. The right side of the square crosses the
rectangle's edges at the heights `1` and `3`; between them, the exact test at `(4, 2)` shows that the whole
piece is inside the rectangle, so it is not on the boundary of the union.
-/

namespace ComputationalGeometry.Examples

open Point2D Set

/-- The rectangle `[2, 6] × [1, 3]`. -/
def overlayRect : RegionExpr := .domain [⟨[⟨2, 1⟩, ⟨6, 1⟩, ⟨6, 3⟩, ⟨2, 3⟩], []⟩]

/-- The part of the square's right side between the heights `1` and `3`. -/
def sidePiece : Set Point2D := {p | p.x = 4 ∧ 1 < p.y ∧ p.y < 3}

theorem convex_sidePiece : Convex ℝ sidePiece := by
  rintro p ⟨h1, h2⟩ q ⟨h3, h4⟩ s t hs ht hst
  refine ⟨?_, ?_⟩
  · rw [x_add, x_smul, x_smul, h1, h3, ← add_mul, hst, one_mul]
  · have h := convex_Ioo (1 : ℝ) 3 h2 h4 hs ht hst
    simpa only [mem_Ioo, y_add, y_smul, smul_eq_mul] using h

theorem disjoint_sidePiece : Disjoint sidePiece overlayRect.onEdges := by
  refine disjoint_left.mpr ?_
  rintro p ⟨h1, h2, h3⟩ ⟨r, hr, i, hi⟩
  obtain rfl : r = [⟨2, 1⟩, ⟨6, 1⟩, ⟨6, 3⟩, ⟨2, 3⟩] := by
    simpa [overlayRect, RegionExpr.rings] using hr
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi
  change Fin 4 at i
  fin_cases i
  · change 1 < (s • mk ((2 : ℤ) : ℝ) ((1 : ℤ) : ℝ) + t • mk ((6 : ℤ) : ℝ) ((1 : ℤ) : ℝ)).y at h2
    simp at h2; linarith
  · change (s • mk ((6 : ℤ) : ℝ) ((1 : ℤ) : ℝ) + t • mk ((6 : ℤ) : ℝ) ((3 : ℤ) : ℝ)).x = 4 at h1
    simp at h1; linarith
  · change (s • mk ((6 : ℤ) : ℝ) ((3 : ℤ) : ℝ) + t • mk ((2 : ℤ) : ℝ) ((3 : ℤ) : ℝ)).y < 3 at h3
    simp at h3; linarith
  · change (s • mk ((2 : ℤ) : ℝ) ((3 : ℤ) : ℝ) + t • mk ((2 : ℤ) : ℝ) ((1 : ℤ) : ℝ)).x = 4 at h1
    simp at h1; linarith

theorem sidePiece_subset : sidePiece ⊆ overlayRect.toSet :=
  (overlayRect.subset_iff_memI convex_sidePiece.isPreconnected disjoint_sidePiece (p := ⟨4, 2⟩)
    ⟨by simp [IPoint.toPoint2D], by simp [IPoint.toPoint2D], by norm_num [IPoint.toPoint2D]⟩).mpr
    (by decide)

/-- No point of the piece is on the boundary of a union with the rectangle. -/
theorem sidePiece_not_on_union (A : Set Point2D) :
    Disjoint sidePiece (frontier (A ∪ overlayRect.toSet)) := by
  refine disjoint_left.mpr fun p hp hf => ?_
  have hB : p ∉ frontier overlayRect.toSet := fun h =>
    disjoint_left.mp disjoint_sidePiece hp (overlayRect.frontier_toSet_subset h)
  rcases frontier_union_subset _ _ hf with h | h
  · exact (mem_frontier_union_iff h.1 hB).mp hf (sidePiece_subset hp)
  · exact hB h.2

end ComputationalGeometry.Examples
