import LeanComputationalGeometry.Buffer
import LeanComputationalGeometry.Extremal.Area

/-!
# Checks on the areas of union, intersection and difference, and swapped axes

Two programs that compute Boolean operations are compared by the areas of their results. The areas of the four
operations on the same two shapes are not independent.

* `area_union_add_inter`, `area_sdiff_add_inter`, `area_symmDiff`: **the relations between them**, for any two
  measurable sets of finite area, so for polygons.
* `abs_area_sub_le_symmDiff`: two results differ in area by at most the area of the set in which they differ. Equal
  areas do not say that the results are equal.
* `PolygonWithHoles.measurableSet_region`: regions of polygons with holes are measurable.
* `RawPolygon.signedArea2_swapAxes`: **exchanging the two coordinates turns every ring around**: the signed area
  changes its sign, so outer rings and holes trade places for a program that reads the direction.
-/

namespace ComputationalGeometry

open MeasureTheory Set Point2D

section Areas

variable {A B : Set Point2D}

/-- **Union and intersection.** -/
theorem area_union_add_inter (hB : MeasurableSet B) (hA' : volume A ≠ ⊤) (hB' : volume B ≠ ⊤) :
    volume.real (A ∪ B) + volume.real (A ∩ B) = volume.real A + volume.real B :=
  measureReal_union_add_inter hB hA' hB'

/-- **Difference and intersection.** -/
theorem area_sdiff_add_inter (hB : MeasurableSet B) (hA' : volume A ≠ ⊤) :
    volume.real (A \ B) + volume.real (A ∩ B) = volume.real A :=
  measureReal_sdiff_add_inter hB hA'

/-- **Symmetric difference**: the union without the intersection. -/
theorem area_symmDiff (hA : MeasurableSet A) (hB : MeasurableSet B) (hA' : volume A ≠ ⊤) (hB' : volume B ≠ ⊤) :
    volume.real (symmDiff A B) = volume.real A + volume.real B - 2 * volume.real (A ∩ B) := by
  have h1 := area_sdiff_add_inter hB hA'
  have h2 := area_sdiff_add_inter hA hB'
  rw [inter_comm] at h2
  have h3 : volume.real (symmDiff A B) = volume.real (A \ B) + volume.real (B \ A) :=
    measureReal_union (disjoint_sdiff_sdiff) (hB.diff hA)
      (ne_top_of_le_ne_top hA' (measure_mono sdiff_subset)) (ne_top_of_le_ne_top hB' (measure_mono sdiff_subset))
  linarith

/-- **Two results differ in area by at most the area in which they differ.** -/
theorem abs_area_sub_le_symmDiff (hA : MeasurableSet A) (hB : MeasurableSet B) (hA' : volume A ≠ ⊤)
    (hB' : volume B ≠ ⊤) : |volume.real A - volume.real B| ≤ volume.real (symmDiff A B) := by
  have h1 := area_sdiff_add_inter hB hA'
  have h2 := area_sdiff_add_inter hA hB'
  rw [inter_comm] at h2
  rw [area_symmDiff hA hB hA' hB', abs_le]
  have p1 : 0 ≤ volume.real (A \ B) := measureReal_nonneg
  have p2 : 0 ≤ volume.real (B \ A) := measureReal_nonneg
  constructor <;> linarith

end Areas

theorem PolygonWithHoles.measurableSet_region (P : PolygonWithHoles) : MeasurableSet P.region := by
  unfold PolygonWithHoles.region
  exact P.outer.isClosed_region.measurableSet.diff
    (MeasurableSet.biUnion (List.finite_toSet P.holes).countable fun h _ => h.isOpen_openRegion.measurableSet)

/-! ## Swapped axes -/

/-- Latitude first instead of longitude first. -/
noncomputable def swapAxes (p : Point2D) : Point2D := Point2D.mk p.y p.x

theorem swapAxes_swapAxes (p : Point2D) : swapAxes (swapAxes p) = p := Point2D.ext rfl rfl

/-- Swapping the axes keeps distances. -/
theorem sqDist_swapAxes (p q : Point2D) : sqDist (swapAxes p) (swapAxes q) = sqDist p q := by
  simp only [sqDist, swapAxes, x_mk, y_mk]; ring

/-- **It turns left into right.** -/
theorem orient_swapAxes (a b c : Point2D) : orient (swapAxes a) (swapAxes b) (swapAxes c) = -orient a b c := by
  simp only [orient_def, swapAxes, x_mk, y_mk]; ring

namespace RawPolygon

/-- The ring with its axes swapped. -/
noncomputable def swapAxes (P : RawPolygon) : RawPolygon :=
  ⟨P.n, fun i => ComputationalGeometry.swapAxes (P.vertex i)⟩

/-- **The signed area changes its sign.** -/
theorem signedArea2_swapAxes (P : RawPolygon) : P.swapAxes.signedArea2 = -P.signedArea2 := by
  unfold signedArea2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change cross (ComputationalGeometry.swapAxes (P.vertex i)) (ComputationalGeometry.swapAxes (P.vertex (P.next i))) = _
  simp only [cross, ComputationalGeometry.swapAxes, x_mk, y_mk]; ring

/-- Counterclockwise becomes clockwise. -/
theorem isCW_swapAxes_iff (P : RawPolygon) : P.swapAxes.IsCW ↔ P.IsCCW := by
  change P.swapAxes.signedArea2 < 0 ↔ 0 < P.signedArea2
  rw [signedArea2_swapAxes, neg_lt_zero]

end RawPolygon

end ComputationalGeometry
