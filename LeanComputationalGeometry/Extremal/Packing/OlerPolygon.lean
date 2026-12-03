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

/-- A selected diagonal gives the Oler local estimate when it dominates all
four sides and its opposite-angle pair has sum at most `π`. This formulation
does not require the other diagonal to be longest as well. -/
theorem RawPolygon.StrictlyConvex.oler_local_estimate_of_selected_diagonal
    {A B C D : Point2D}
    (hQ : (olerQuadrilateralRing A B C D).StrictlyConvex)
    (hAB : 1 ≤ dist A B) (hBC : 1 ≤ dist B C)
    (hCD : 1 ≤ dist C D) (hDA : 1 ≤ dist D A)
    (hchoice :
      (dist A B ≤ dist A C ∧ dist B C ≤ dist A C ∧
        dist C D ≤ dist A C ∧ dist D A ≤ dist A C ∧
        ∠ A B C + ∠ A D C ≤ Real.pi) ∨
      (dist A B ≤ dist B D ∧ dist B C ≤ dist B D ∧
        dist C D ≤ dist B D ∧ dist D A ≤ dist B D ∧
        ∠ B A D + ∠ B C D ≤ Real.pi)) :
    dist A B + dist B C + dist C D + dist D A ≤
      4 / Real.sqrt 3 * ((orient A B C + orient A C D) / 2) + 2 := by
  have ho := hQ.quadrilateral_diagonal_orientations
  rcases hchoice with ⟨hAB_AC, hBC_AC, hCD_AC, hDA_AC, hangle⟩ |
      ⟨hAB_BD, hBC_BD, hCD_BD, hDA_BD, hangle⟩
  · have hABCnc : ¬Collinear ℝ ({A, B, C} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear A B C).2 hc
      linarith [ho.1]
    have hACDnc : ¬Collinear ℝ ({A, C, D} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear A C D).2 hc
      linarith [ho.2.1]
    have hADCnc : ¬Collinear ℝ ({A, D, C} : Set Point2D) := by
      intro hc
      have hs : ({A, D, C} : Set Point2D) = {A, C, D} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact hACDnc (hs ▸ hc)
    have hAD_AC : dist A D ≤ dist A C := by simpa [dist_comm] using hDA_AC
    have hDC_AC : dist D C ≤ dist A C := by simpa [dist_comm] using hCD_AC
    exact oler_quadrilateral_inequality_of_diagonal_data_of_ccw
      hABCnc hADCnc ho.1.le ho.2.1.le hAB hBC hCD hDA
      hAB_AC hBC_AC hAD_AC hDC_AC hangle
  · have hBCDnc : ¬Collinear ℝ ({B, C, D} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear B C D).2 hc
      linarith [ho.2.2.1]
    have hBDA_nc : ¬Collinear ℝ ({B, D, A} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear B D A).2 hc
      linarith [ho.2.2.2]
    have hBADnc : ¬Collinear ℝ ({B, A, D} : Set Point2D) := by
      intro hc
      have hs : ({B, A, D} : Set Point2D) = {B, D, A} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact hBDA_nc (hs ▸ hc)
    have hBA_BD : dist B A ≤ dist B D := by simpa [dist_comm] using hAB_BD
    have hAD_BD : dist A D ≤ dist B D := by simpa [dist_comm] using hDA_BD
    have hlocal := oler_quadrilateral_inequality_of_diagonal_data_of_ccw
      (A := B) (B := C) (C := D) (D := A)
      hBCDnc hBADnc ho.2.2.1.le ho.2.2.2.le hBC hCD hDA hAB
      hBC_BD hCD_BD hBA_BD hAD_BD (by simpa [add_comm] using hangle)
    have harea : orient A B C + orient A C D =
        orient B C D + orient B D A := by
      calc
        orient A B C + orient A C D = orient A B D + orient B C D :=
          orient_sum_eq_of_quadrilateral_diagonal
        _ = orient B D A + orient B C D := by rw [orient_rotate A B D]
        _ = orient B C D + orient B D A := by ring
    calc
      dist A B + dist B C + dist C D + dist D A =
          dist B C + dist C D + dist D A + dist A B := by ring
      _ ≤ 4 / Real.sqrt 3 * ((orient B C D + orient B D A) / 2) + 2 := hlocal
      _ = 4 / Real.sqrt 3 * ((orient A B C + orient A C D) / 2) + 2 := by rw [← harea]

/-- A strictly convex quadrilateral whose two diagonals dominate every side
satisfies Oler's local perimeter estimate. The angle selection chooses which
diagonal split supplies the estimate; signed-area compatibility identifies
both split areas with the same quadrilateral area. -/
theorem RawPolygon.StrictlyConvex.oler_local_estimate_of_both_diagonals_longest
    {A B C D : Point2D}
    (hQ : (olerQuadrilateralRing A B C D).StrictlyConvex)
    (hAB : 1 ≤ dist A B) (hBC : 1 ≤ dist B C)
    (hCD : 1 ≤ dist C D) (hDA : 1 ≤ dist D A)
    (hAB_AC : dist A B ≤ dist A C) (hBC_AC : dist B C ≤ dist A C)
    (hCD_AC : dist C D ≤ dist A C) (hDA_AC : dist D A ≤ dist A C)
    (hAB_BD : dist A B ≤ dist B D) (hBC_BD : dist B C ≤ dist B D)
    (hCD_BD : dist C D ≤ dist B D) (hDA_BD : dist D A ≤ dist B D) :
    dist A B + dist B C + dist C D + dist D A ≤
      4 / Real.sqrt 3 * ((orient A B C + orient A C D) / 2) + 2 := by
  have ho := hQ.quadrilateral_diagonal_orientations
  rcases hQ.quadrilateral_opposite_angle_sum_choice with hACangle | hBDangle
  · have hABCnc : ¬Collinear ℝ ({A, B, C} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear A B C).2 hc
      linarith [ho.1]
    have hACDnc : ¬Collinear ℝ ({A, C, D} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear A C D).2 hc
      linarith [ho.2.1]
    have hADCnc : ¬Collinear ℝ ({A, D, C} : Set Point2D) := by
      intro hc
      have hs : ({A, D, C} : Set Point2D) = {A, C, D} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact hACDnc (hs ▸ hc)
    have hAD_AC : dist A D ≤ dist A C := by simpa [dist_comm] using hDA_AC
    have hDC_AC : dist D C ≤ dist A C := by simpa [dist_comm] using hCD_AC
    exact oler_quadrilateral_inequality_of_diagonal_data_of_ccw
      hABCnc hADCnc ho.1.le ho.2.1.le hAB hBC hCD hDA
      hAB_AC hBC_AC hAD_AC hDC_AC hACangle
  · have hBCDnc : ¬Collinear ℝ ({B, C, D} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear B C D).2 hc
      linarith [ho.2.2.1]
    have hBDA_nc : ¬Collinear ℝ ({B, D, A} : Set Point2D) := by
      intro hc
      have hz := (orient_eq_zero_iff_collinear B D A).2 hc
      linarith [ho.2.2.2]
    have hBADnc : ¬Collinear ℝ ({B, A, D} : Set Point2D) := by
      intro hc
      have hs : ({B, A, D} : Set Point2D) = {B, D, A} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact hBDA_nc (hs ▸ hc)
    have hBA_BD : dist B A ≤ dist B D := by simpa [dist_comm] using hAB_BD
    have hAD_BD : dist A D ≤ dist B D := by simpa [dist_comm] using hDA_BD
    have hlocal := oler_quadrilateral_inequality_of_diagonal_data_of_ccw
      (A := B) (B := C) (C := D) (D := A)
      hBCDnc hBADnc ho.2.2.1.le ho.2.2.2.le hBC hCD hDA hAB
      hBC_BD hCD_BD hBA_BD hAD_BD (by linarith [hBDangle])
    have harea : orient A B C + orient A C D =
        orient B C D + orient B D A := by
      calc
        orient A B C + orient A C D = orient A B D + orient B C D :=
          orient_sum_eq_of_quadrilateral_diagonal
        _ = orient B D A + orient B C D := by rw [orient_rotate A B D]
        _ = orient B C D + orient B D A := by ring
    calc
      dist A B + dist B C + dist C D + dist D A =
          dist B C + dist C D + dist D A + dist A B := by ring
      _ ≤ 4 / Real.sqrt 3 * ((orient B C D + orient B D A) / 2) + 2 := hlocal
      _ = 4 / Real.sqrt 3 * ((orient A B C + orient A C D) / 2) + 2 := by rw [← harea]

end ComputationalGeometry
