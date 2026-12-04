import LeanComputationalGeometry.Extremal.Packing.Oler
import LeanComputationalGeometry.Extremal.Packing.SimplicialComplex
import LeanComputationalGeometry.Polygon.StrictConvex
import LeanComputationalGeometry.Polygon.ConvexRegion
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Strictly convex quadrilaterals for Oler's local estimate -/

namespace ComputationalGeometry

open Point2D EuclideanGeometry

/-- The ordered four-vertex ring used to state the quadrilateral bridge. -/
def olerQuadrilateralRing (A B C D : Point2D) : RawPolygon :=
  ⟨4, ![A, B, C, D]⟩

/-- A pair of points on opposite sides of a baseline, each projecting strictly
inside its segment, determines a strictly convex quadrilateral in the order
`A, D, B, C`. -/
theorem olerQuadrilateralRing_strictlyConvex_of_projection_bounds
    {A B C D : Point2D} (hAB : A ≠ B)
    (hCproj : 0 < dot (C - A) (B - A) ∧
      dot (C - A) (B - A) < sqDist B A)
    (hDproj : 0 < dot (D - A) (B - A) ∧
      dot (D - A) (B - A) < sqDist B A)
    (hCside : 0 < orient A B C) (hDside : orient A B D < 0) :
    (olerQuadrilateralRing A D B C).StrictlyConvex := by
  let L := dot (B - A) (B - A)
  let sC := dot (C - A) (B - A)
  let sD := dot (D - A) (B - A)
  let tC := orient A B C
  let tD := orient A B D
  have hL : 0 < L := by
    dsimp [L]
    rw [← sqDist_eq_dot B A]
    have hne : sqDist B A ≠ 0 := by
      intro h
      exact hAB ((sqDist_eq_zero B A).mp h).symm
    exact lt_of_le_of_ne (sqDist_nonneg B A) (Ne.symm hne)
  have hsC : 0 < sC := hCproj.1
  have hsC' : sC < L := by simpa [L, ← sqDist_eq_dot B A] using hCproj.2
  have hsD : 0 < sD := hDproj.1
  have hsD' : sD < L := by simpa [L, ← sqDist_eq_dot B A] using hDproj.2
  have htC : 0 < tC := hCside
  have htD : tD < 0 := hDside
  have hADBC : orient A D C * L = sD * tC - tD * sC := by
    have h := orient_mul_sqDist_eq_projected_det A B A D C
    rw [sqDist_eq_dot B A] at h
    simp only [orient_self₁₃] at h
    dsimp [L, sD, tC, tD, sC, dot] at h ⊢
    linear_combination h
  have hDBCA : orient D B A * L = -L * tD := by
    have h := orient_mul_sqDist_eq_projected_det A B D B A
    rw [sqDist_eq_dot B A] at h
    simp only [orient_self₁₃, orient_self₂₃] at h
    dsimp [L, sD, tD, dot] at h ⊢
    linear_combination h
  have hDBCC : orient D B C * L = (L - sD) * tC + tD * (sC - L) := by
    have h := orient_mul_sqDist_eq_projected_det A B D B C
    rw [sqDist_eq_dot B A] at h
    simp only [orient_self₂₃] at h
    dsimp [L, sD, tD, sC, tC, dot] at h ⊢
    linear_combination h
  have hBCDA : orient B C D * L = (L - sC) * (-tD) + tC * (L - sD) := by
    have h := orient_mul_sqDist_eq_projected_det A B B C D
    rw [sqDist_eq_dot B A] at h
    simp only [orient_self₂₃] at h
    dsimp [L, sC, sD, tC, tD, dot] at h ⊢
    linear_combination h
  have hCADD : orient C A D * L = tC * sD - sC * tD := by
    have h := orient_mul_sqDist_eq_projected_det A B C A D
    rw [sqDist_eq_dot B A] at h
    simp only [orient_self₁₃] at h
    dsimp [L, sC, sD, tC, tD, dot] at h ⊢
    linear_combination h
  have hADB : 0 < orient A D B := by
    rw [orient_swap₂₃]
    change 0 < -tD
    linarith
  have hADC : 0 < orient A D C := by
    have hprod1 : 0 < sD * tC := mul_pos hsD htC
    have hprod2 : 0 < -tD * sC := mul_pos (neg_pos.mpr htD) hsC
    have hsum : 0 < sD * tC - tD * sC := by nlinarith
    have hmul : 0 < orient A D C * L := by rw [hADBC]; exact hsum
    rcases mul_pos_iff.mp hmul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact hpos
    · linarith
  have hDBA : 0 < orient D B A := by
    have hsum : 0 < -L * tD := by
      calc
        0 < L * (-tD) := mul_pos hL (neg_pos.mpr htD)
        _ = -L * tD := by ring
    have hmul : 0 < orient D B A * L := by rw [hDBCA]; exact hsum
    rcases mul_pos_iff.mp hmul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact hpos
    · linarith
  have hDBC : 0 < orient D B C := by
    have hprod1 : 0 < (L - sD) * tC := mul_pos (by linarith) htC
    have hprod2 : 0 < tD * (sC - L) := by
      have h := mul_pos (neg_pos.mpr htD) (by linarith : 0 < L - sC)
      nlinarith
    have hsum : 0 < (L - sD) * tC + tD * (sC - L) := by nlinarith
    have hmul : 0 < orient D B C * L := by rw [hDBCC]; exact hsum
    rcases mul_pos_iff.mp hmul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact hpos
    · linarith
  have hBCD : 0 < orient B C D := by
    have hprod1 : 0 < (L - sC) * (-tD) := mul_pos (by linarith) (neg_pos.mpr htD)
    have hprod2 : 0 < tC * (L - sD) := mul_pos htC (by linarith)
    have hsum : 0 < (L - sC) * (-tD) + tC * (L - sD) := by nlinarith
    have hmul : 0 < orient B C D * L := by rw [hBCDA]; exact hsum
    rcases mul_pos_iff.mp hmul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact hpos
    · linarith
  have hBCA : 0 < orient B C A := by
    rw [orient_rotate]
    exact htC
  have hCAB : 0 < orient C A B := by
    rw [orient_rotate, orient_rotate]
    exact htC
  have hCAD : 0 < orient C A D := by
    have hprod1 : 0 < tC * sD := mul_pos htC hsD
    have hprod2 : 0 < -sC * tD := by
      have h := mul_pos hsC (neg_pos.mpr htD)
      nlinarith
    have hsum : 0 < tC * sD - sC * tD := by nlinarith
    have hmul : 0 < orient C A D * L := by rw [hCADD]; exact hsum
    rcases mul_pos_iff.mp hmul with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact hpos
    · linarith
  change ∀ i j, j ≠ i → j ≠ finRotate 4 i →
    0 < orient (![A, D, B, C] i) (![A, D, B, C] (finRotate 4 i)) (![A, D, B, C] j)
  have hn0 : finRotate 4 (0 : Fin 4) = 1 := by decide
  have hn1 : finRotate 4 (1 : Fin 4) = 2 := by decide
  have hn2 : finRotate 4 (2 : Fin 4) = 3 := by decide
  have hn3 : finRotate 4 (3 : Fin 4) = 0 := by decide
  intro i j hji hjnext
  fin_cases i
  · have hn : finRotate 4 (0 : Fin 4) = 1 := hn0
    fin_cases j
    · exact (hji rfl).elim
    · exact (hjnext hn.symm).elim
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hADB
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hADC
  · have hn : finRotate 4 (1 : Fin 4) = 2 := hn1
    fin_cases j
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hDBA
    · exact (hji rfl).elim
    · exact (hjnext hn.symm).elim
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hDBC
  · have hn : finRotate 4 (2 : Fin 4) = 3 := hn2
    fin_cases j
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hBCA
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hBCD
    · exact (hji rfl).elim
    · exact (hjnext hn.symm).elim
  · have hn : finRotate 4 (3 : Fin 4) = 0 := hn3
    fin_cases j
    · exact (hjnext hn.symm).elim
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCAD
    · simpa [hn, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCAB
    · exact (hji rfl).elim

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

/-- Any three distinct vertices of a strictly convex quadrilateral are
noncollinear. The claim is local to its four vertices, so unrelated points in
the ambient configuration may be collinear. -/
theorem olerQuadrilateralRing_noThreeCollinear
    {n : ℕ} {x : Fin n → Point2D} (a b c d : Fin n)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    ∀ i j k, i ∈ ({a, b, c, d} : Finset (Fin n)) →
      j ∈ ({a, b, c, d} : Finset (Fin n)) →
      k ∈ ({a, b, c, d} : Finset (Fin n)) →
      i ≠ j → i ≠ k → j ≠ k → orient (x i) (x j) (x k) ≠ 0 := by
  have hquad := hSC.quadrilateral_diagonal_orientations
  have hnc₁ : ¬ Collinear ℝ ({x a, x d, x b} : Set Point2D) := by
    intro hc
    have hz := (orient_eq_zero_iff_collinear (x a) (x d) (x b)).mpr hc
    linarith [hquad.1]
  have hnc₂ : ¬ Collinear ℝ ({x a, x b, x c} : Set Point2D) := by
    intro hc
    have hz := (orient_eq_zero_iff_collinear (x a) (x b) (x c)).mpr hc
    linarith [hquad.2.1]
  have hnc₃ : ¬ Collinear ℝ ({x d, x b, x c} : Set Point2D) := by
    intro hc
    have hz := (orient_eq_zero_iff_collinear (x d) (x b) (x c)).mpr hc
    linarith [hquad.2.2]
  have hnc₄ : ¬ Collinear ℝ ({x d, x c, x a} : Set Point2D) := by
    intro hc
    have hz := (orient_eq_zero_iff_collinear (x d) (x c) (x a)).mpr hc
    linarith [hquad.2.2.2]
  intro i j k hi hj hk hij hik hjk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl
  all_goals simp_all
  all_goals
    intro hz
    have hc := (orient_eq_zero_iff_collinear _ _ _).mp hz
    first
    | exact hnc₁ (hc.subset (by grind))
    | exact hnc₂ (hc.subset (by grind))
    | exact hnc₃ (hc.subset (by grind))
    | exact hnc₄ (hc.subset (by grind))

/-- A strictly convex quadrilateral admits both diagonal fan triangulations.
The first fan uses diagonal `A-C`; the cyclically shifted fan uses `B-D`.
Both cover the same polygonal region. -/
theorem olerQuadrilateralRing_two_fan_regions
    {A B C D : Point2D} (hSC : (olerQuadrilateralRing A B C D).StrictlyConvex) :
    (olerQuadrilateralRing A B C D).region =
        (⟨A, B, C⟩ : Triangle).toSet ∪ (⟨A, C, D⟩ : Triangle).toSet ∧
      (olerQuadrilateralRing A B C D).region =
        (⟨B, C, D⟩ : Triangle).toSet ∪ (⟨B, D, A⟩ : Triangle).toSet := by
  let P := olerQuadrilateralRing A B C D
  have horient := hSC.quadrilateral_diagonal_orientations
  obtain ⟨hABC, hACD, hBCD, hBDA⟩ := horient
  have hDAB : 0 < orient D A B := by rw [orient_rotate B D A]; exact hBDA
  have hCDA : 0 < orient C D A := by rw [orient_rotate A C D]; exact hACD
  have hLC : P.LocallyConvex := by
    intro i
    fin_cases i
    · change 0 < orient D A B
      exact hDAB
    · change 0 < orient A B C
      exact hABC
    · change 0 < orient B C D
      exact hBCD
    · change 0 < orient C D A
      exact hCDA
  have h3 : 3 ≤ P.n := by norm_num [P, olerQuadrilateralRing]
  have hsim := hSC.isSimple hLC h3
  have hfan := P.isTriangulation_fan hSC h3
  have hreg : P.region =
      (⟨A, B, C⟩ : Triangle).toSet ∪ (⟨A, C, D⟩ : Triangle).toSet := by
    ext p
    rw [hfan.mem_region_iff hsim]
    change (∃ t : Fin 4 × Fin 4 × Fin 4,
      t ∈ [(0, 1, 2), (0, 2, 3)] ∧
        p ∈ (P.idxTriangle t).toSet) ↔ _
    constructor
    · rintro ⟨t, ht, hp⟩
      have ht' : t = (0, 1, 2) ∨ t = (0, 2, 3) := by simpa using ht
      rcases ht' with ht | ht
      · subst t
        exact Or.inl (by simpa [P, olerQuadrilateralRing, RawPolygon.idxTriangle] using hp)
      · subst t
        exact Or.inr (by simpa [P, olerQuadrilateralRing, RawPolygon.idxTriangle] using hp)
    · rintro (hp | hp)
      · exact ⟨(0, 1, 2), by simp,
          (by simpa [P, olerQuadrilateralRing, RawPolygon.idxTriangle] using hp)⟩
      · exact ⟨(0, 2, 3), by simp,
          (by simpa [P, olerQuadrilateralRing, RawPolygon.idxTriangle] using hp)⟩
  have hSC' : P.rotate.StrictlyConvex := hSC.rotate
  have hLC' : P.rotate.LocallyConvex := by
    intro i
    fin_cases i
    · change 0 < orient A B C
      exact hABC
    · change 0 < orient B C D
      exact hBCD
    · change 0 < orient C D A
      exact hCDA
    · change 0 < orient D A B
      exact hDAB
  have h3' : 3 ≤ P.rotate.n := by norm_num [P, olerQuadrilateralRing, RawPolygon.rotate]
  have hsim' := hSC'.isSimple hLC' h3'
  have hfan' := P.rotate.isTriangulation_fan hSC' h3'
  have hreg' : P.rotate.region =
      (⟨B, C, D⟩ : Triangle).toSet ∪ (⟨B, D, A⟩ : Triangle).toSet := by
    ext p
    rw [hfan'.mem_region_iff hsim']
    change (∃ t : Fin 4 × Fin 4 × Fin 4,
      t ∈ [(0, 1, 2), (0, 2, 3)] ∧
        p ∈ (P.rotate.idxTriangle t).toSet) ↔ _
    constructor
    · rintro ⟨t, ht, hp⟩
      have ht' : t = (0, 1, 2) ∨ t = (0, 2, 3) := by simpa using ht
      rcases ht' with ht | ht
      · subst t
        exact Or.inl (by simpa [P, olerQuadrilateralRing, RawPolygon.rotate,
          RawPolygon.idxTriangle] using hp)
      · subst t
        exact Or.inr (by simpa [P, olerQuadrilateralRing, RawPolygon.rotate,
          RawPolygon.idxTriangle] using hp)
    · rintro (hp | hp)
      · exact ⟨(0, 1, 2), by simp,
          (by simpa [P, olerQuadrilateralRing, RawPolygon.rotate,
            RawPolygon.idxTriangle] using hp)⟩
      · exact ⟨(0, 2, 3), by simp,
          (by simpa [P, olerQuadrilateralRing, RawPolygon.rotate,
            RawPolygon.idxTriangle] using hp)⟩
  constructor
  · exact hreg
  · rw [← RawPolygon.region_rotate, hreg']

/-- The two diagonal triangulations of a strictly convex quadrilateral have
the same realization as unions of indexed simplex hulls. This is the local
geometric equality needed when replacing the longest edge by the other
diagonal in a simplicial complex. -/
theorem simplexHull_twoTriangles_eq_of_strictlyConvex
    {n : ℕ} (x : Fin n → Point2D) (a b c d : Fin n)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    simplexHull x ({a, b, c} : Finset (Fin n)) ∪
        simplexHull x ({a, b, d} : Finset (Fin n)) =
      simplexHull x ({a, c, d} : Finset (Fin n)) ∪
        simplexHull x ({b, c, d} : Finset (Fin n)) := by
  let A := x a
  let B := x d
  let C := x b
  let D := x c
  have hfan := olerQuadrilateralRing_two_fan_regions hSC
  have htriangleSetEq (P Q R P' Q' R' : Point2D)
      (hvertices : ({P, Q, R} : Set Point2D) = {P', Q', R'}) :
      (⟨P, Q, R⟩ : Triangle).toSet = (⟨P', Q', R'⟩ : Triangle).toSet := by
    unfold Triangle.toSet
    rw [hvertices]
  have hOld1 : simplexHull x ({a, b, c} : Finset (Fin n)) =
      (⟨A, C, D⟩ : Triangle).toSet := by
    rw [PlanarSimplicialComplex.simplexHull_triple_eq_triangle_toSet]
  have hOld2 : simplexHull x ({a, b, d} : Finset (Fin n)) =
      (⟨A, B, C⟩ : Triangle).toSet := by
    rw [PlanarSimplicialComplex.simplexHull_triple_eq_triangle_toSet]
    apply htriangleSetEq A C B A B C
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hNew1 : simplexHull x ({a, c, d} : Finset (Fin n)) =
      (⟨B, D, A⟩ : Triangle).toSet := by
    rw [PlanarSimplicialComplex.simplexHull_triple_eq_triangle_toSet]
    apply htriangleSetEq A D B B D A
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hNew2 : simplexHull x ({b, c, d} : Finset (Fin n)) =
      (⟨B, C, D⟩ : Triangle).toSet := by
    rw [PlanarSimplicialComplex.simplexHull_triple_eq_triangle_toSet]
    apply htriangleSetEq C D B B C D
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hOld1, hOld2, hNew1, hNew2]
  calc
    (⟨A, C, D⟩ : Triangle).toSet ∪ (⟨A, B, C⟩ : Triangle).toSet =
        (olerQuadrilateralRing A B C D).region := by
          rw [Set.union_comm]
          exact hfan.1.symm
    _ = (⟨B, D, A⟩ : Triangle).toSet ∪ (⟨B, C, D⟩ : Triangle).toSet := by
      rw [Set.union_comm]
      exact hfan.2

/-- The diagonals of a strictly convex quadrilateral properly intersect. -/
theorem olerQuadrilateralRing_diagonals_properlyIntersect
    {A B C D : Point2D}
    (hSC : (olerQuadrilateralRing A B C D).StrictlyConvex) :
    ProperlyIntersect ⟨A, C⟩ ⟨D, B⟩ := by
  obtain ⟨hABC, hACD, hBCD, hBDA⟩ := hSC.quadrilateral_diagonal_orientations
  have hACB : orient A C B < 0 := by
    rw [orient_swap₂₃]
    linarith
  have hDBA : orient D B A < 0 := by
    rw [orient_swap₁₂]
    linarith
  have hDBC : 0 < orient D B C := by
    rw [← orient_rotate]
    exact hBCD
  have hcross : CrossTest ⟨A, C⟩ ⟨D, B⟩ := by
    refine ⟨?_, ?_⟩
    · change orient A C D * orient A C B < 0
      exact mul_neg_of_pos_of_neg hACD hACB
    · change orient D B A * orient D B C < 0
      exact mul_neg_of_neg_of_pos hDBA hDBC
  exact (properlyIntersect_iff_crossTest _ _).2 hcross

/-- The alternate diagonal of a strictly convex quadrilateral cannot already
be an edge of the original simplicial complex: it properly crosses the old
diagonal, while distinct complex edges have disjoint realizations. -/
theorem otherDiagonal_not_edge_of_strictlyConvex
    {n : ℕ} {x : Fin n → Point2D} (K : PlanarSimplicialComplex x)
    (a b c d : Fin n)
    (hdistinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hcentral : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    ({c, d} : Finset (Fin n)) ∉ K.edges := by
  intro hnew
  rcases hdistinct with ⟨hab, hac, had, hbc, hbd, hcd⟩
  let s : Segment := ⟨x a, x b⟩
  let t : Segment := ⟨x c, x d⟩
  have hproper : ProperlyIntersect s t := by
    simpa [s, t] using
      olerQuadrilateralRing_diagonals_properlyIntersect
        (A := x a) (B := x d) (C := x b) (D := x c) hSC
  obtain ⟨p, hpS, hpT⟩ := hproper.2
  have hcentralFace : ({a, b} : Finset (Fin n)) ∈ K.faces :=
    (Finset.mem_filter.mp hcentral).1
  have hnewFace : ({c, d} : Finset (Fin n)) ∈ K.faces :=
    (Finset.mem_filter.mp hnew).1
  have hindices : ({a, b} : Finset (Fin n)) ∩ {c, d} = ∅ := by
    ext i
    simp [hac, had, hbc, hbd]
  have hfaces := K.geometric_intersection hcentralFace hnewFace
  have hsegments : s.toSet ∩ t.toSet = ∅ := by
    simpa [simplexHull, s, t, Segment.toSet, convexHull_pair, hindices] using hfaces
  have hpoint : p ∈ s.toSet ∩ t.toSet :=
    ⟨s.relInterior_subset_toSet hpS, t.relInterior_subset_toSet hpT⟩
  rw [hsegments] at hpoint
  exact hpoint

/-- A longest edge with two incident faces determines a strictly convex
quadrilateral whose shared edge is the baseline. The two third vertices are
ordered by which side of that baseline they occupy. -/
theorem PlanarSimplicialComplex.exists_strictlyConvex_incidentQuadrilateral
    {n : ℕ} {x : Fin n → Point2D} (K : PlanarSimplicialComplex x)
    {e : Finset (Fin n)} (he : e.card = 2)
    (hcard : (K.incidentTriangles e).card = 2)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    ∃ a b c d,
      e = {a, b} ∧
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles ∧
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles ∧
      (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex := by
  obtain ⟨a, b, c, d, heq, htri₁, htri₂, hab, hac, hbc, had, hbd, hcd,
      hside, hcLower, hcUpper, hdLower, hdUpper⟩ :=
    K.two_incident_third_vertices_project_between he hcard hmax
  have hAB : x a ≠ x b := by
    intro h
    exact hab (K.vertices_injective h)
  have hcne : orient (x a) (x b) (x c) ≠ 0 := by
    intro h
    rw [h] at hside
    norm_num at hside
  rcases lt_or_gt_of_ne hcne with hcneg | hcpos
  · have hdpos : 0 < orient (x a) (x b) (x d) := by nlinarith [hside]
    refine ⟨a, b, d, c, heq, htri₂, htri₁, ?_⟩
    exact olerQuadrilateralRing_strictlyConvex_of_projection_bounds hAB
      ⟨hdLower, hdUpper⟩ ⟨hcLower, hcUpper⟩ hdpos hcneg
  · have hdneg : orient (x a) (x b) (x d) < 0 := by nlinarith [hside]
    exact ⟨a, b, c, d, heq, htri₁, htri₂,
      olerQuadrilateralRing_strictlyConvex_of_projection_bounds hAB
        ⟨hcLower, hcUpper⟩ ⟨hdLower, hdUpper⟩ hcpos hdneg⟩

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
