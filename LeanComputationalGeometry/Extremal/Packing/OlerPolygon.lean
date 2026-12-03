import LeanComputationalGeometry.Extremal.Packing.Oler
import LeanComputationalGeometry.Polygon.StrictConvex
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Strictly convex quadrilaterals for Oler's local estimate -/

namespace ComputationalGeometry

open Point2D EuclideanGeometry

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

/-- The two triangle angle sums of a strictly convex quadrilateral select an
opposite angle pair summing to at most `π`, or the two endpoint-split sums
whose realization belongs to the alternate diagonal triangulation. -/
theorem RawPolygon.StrictlyConvex.quadrilateral_angle_pair_choice
    {A B C D : Point2D}
    (h : (olerQuadrilateralRing A B C D).StrictlyConvex) :
    ∠ A B C + ∠ A D C ≤ Real.pi ∨
      (∠ B A C + ∠ C A D) + (∠ B C A + ∠ A C D) ≤ Real.pi := by
  have horient := h.quadrilateral_diagonal_orientations
  have hBA : B ≠ A := by
    intro hab
    subst A
    have := horient.1
    simp [orient] at this
  have hDA : D ≠ A := by
    intro hda
    subst A
    have := horient.2.2.2
    simp [orient] at this
  have hABC := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hBA
  have hADC := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hDA
  apply oler_choose_angle_pair_of_two_triangle_sums
  · simpa [EuclideanGeometry.angle_comm, add_comm, add_left_comm, add_assoc] using hABC
  · simpa [EuclideanGeometry.angle_comm, add_comm, add_left_comm, add_assoc] using hADC

/-- For a strictly convex quadrilateral, one of its two pairs of opposite
interior angles sums to at most `π`. The alternate pair follows from the
triangle angle inequality applied to the diagonal angle splits. -/
theorem RawPolygon.StrictlyConvex.quadrilateral_opposite_angle_sum_choice
    {A B C D : Point2D}
    (h : (olerQuadrilateralRing A B C D).StrictlyConvex) :
    ∠ A B C + ∠ A D C ≤ Real.pi ∨ ∠ B A D + ∠ B C D ≤ Real.pi := by
  rcases h.quadrilateral_angle_pair_choice with hAC | hBD
  · exact Or.inl hAC
  · right
    have hA := EuclideanGeometry.angle_le_angle_add_angle A B C D
    have hC := EuclideanGeometry.angle_le_angle_add_angle C B A D
    linarith

end ComputationalGeometry
