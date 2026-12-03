import LeanComputationalGeometry.Extremal.Packing.Oler
import LeanComputationalGeometry.Polygon.StrictConvex

/-! # Strictly convex quadrilaterals for Oler's local estimate -/

namespace ComputationalGeometry

open Point2D

/-- The ordered four-vertex ring used to state the quadrilateral bridge. -/
def olerQuadrilateralRing (A B C D : Point2D) : RawPolygon :=
  ⟨4, ![A, B, C, D]⟩

/-- A strictly convex counterclockwise four-vertex ring has positive
orientations for the four triangles in its two diagonal triangulations. -/
theorem RawPolygon.StrictlyConvex.quadrilateral_diagonal_orientations
    {A B C D : Point2D}
    (h : (olerQuadrilateralRing A B C D).StrictlyConvex) :
    0 < orient A B C ∧ 0 < orient A C D ∧
      0 < orient B C D ∧ 0 < orient B D A := by
  change ∀ i j, j ≠ i → j ≠ finRotate 4 i →
    0 < orient (![A, B, C, D] i) (![A, B, C, D] (finRotate 4 i))
      (![A, B, C, D] j) at h
  have hn0 : finRotate 4 (0 : Fin 4) = 1 := by decide
  have hn1 : finRotate 4 (1 : Fin 4) = 2 := by decide
  have hn2 : finRotate 4 (2 : Fin 4) = 3 := by decide
  have hn3 : finRotate 4 (3 : Fin 4) = 0 := by decide
  have hABC := h 0 2 (by decide) (by rw [hn0]; decide)
  have hCDA := h 2 0 (by decide) (by rw [hn2]; decide)
  have hBCD := h 1 3 (by decide) (by rw [hn1]; decide)
  have hDAB := h 3 1 (by decide) (by rw [hn3]; decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hn0, Matrix.cons_val_zero, Matrix.cons_val_succ] using hABC
  · have hh : 0 < orient C D A := by
      simpa [hn2, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCDA
    simpa [orient_rotate] using hh
  · simpa [hn1, Matrix.cons_val_zero, Matrix.cons_val_succ] using hBCD
  · have hh : 0 < orient D A B := by
      simpa [hn3, Matrix.cons_val_zero, Matrix.cons_val_succ] using hDAB
    simpa [orient_rotate] using hh

end ComputationalGeometry
