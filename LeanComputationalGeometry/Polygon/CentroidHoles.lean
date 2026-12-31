import LeanComputationalGeometry.Polygon.Centroid
import LeanComputationalGeometry.Polygon.Holes
import LeanComputationalGeometry.Polygon.Jordan

/-!
# The centre of mass of a polygon with holes

The sums of the centroid formula are taken **ring by ring**, each ring closed by itself, and then added; the
holes run clockwise, so they count negatively. Joining all points into one list instead would add an edge
from one ring to the next.

* `PolygonWithHoles.windingSum_eq_ite`: the winding numbers of all rings add up to one inside the region and
  to zero outside it, for a valid polygon with rings directed as in RFC 7946.
* `PolygonWithHoles.centreOfMass_x_mul`, `PolygonWithHoles.centreOfMass_y_mul`: **the centre of mass times the
  area is the integral of the position**, counted with this number.

For a polygon where a hole takes away the middle, see `Examples/CentroidHoles.lean`.
-/

namespace ComputationalGeometry

open Set Point2D MeasureTheory

/-! ## Adding up integrals over several rings -/

theorem integral_list_sum {M : ℝ} (G : RawPolygon → ℝ → ℝ → ℝ) (l : List RawPolygon)
    (h1 : ∀ P ∈ l, ∀ y, IntervalIntegrable (G P y) volume (-M) M)
    (h2 : ∀ P ∈ l, IntervalIntegrable (fun y => ∫ x in -M..M, G P y x) volume (-M) M) :
    (∀ y, IntervalIntegrable (fun x => (l.map fun P => G P y x).sum) volume (-M) M) ∧
      IntervalIntegrable (fun y => ∫ x in -M..M, (l.map fun P => G P y x).sum) volume (-M) M ∧
      ∫ y in -M..M, ∫ x in -M..M, (l.map fun P => G P y x).sum =
        (l.map fun P => ∫ y in -M..M, ∫ x in -M..M, G P y x).sum := by
  induction l with
  | nil => simp
  | cons P l ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun Q hQ => h1 Q (List.mem_cons_of_mem _ hQ))
      fun Q hQ => h2 Q (List.mem_cons_of_mem _ hQ)
    have g1 := h1 P List.mem_cons_self
    have g2 := h2 P List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    have e : ∀ y, ∫ x in -M..M, (G P y x + (l.map fun P => G P y x).sum) =
        (∫ x in -M..M, G P y x) + ∫ x in -M..M, (l.map fun P => G P y x).sum := fun y =>
      intervalIntegral.integral_add (g1 y) (i1 y)
    refine ⟨fun y => (g1 y).add (i1 y), ?_, ?_⟩
    · simp_rw [e]; exact g2.add i2
    · simp_rw [e]; rw [intervalIntegral.integral_add g2 i2, i3]

theorem intervalIntegrable_sum {n : ℕ} {f : Fin n → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i, f i x) volume a b := by
  have := IntervalIntegrable.sum Finset.univ fun i _ => h i
  rwa [show ∑ i, f i = fun x => ∑ i, f i x from funext fun x => Finset.sum_apply x _ _] at this

namespace RawPolygon

variable (P : RawPolygon) {M : ℝ}

theorem intervalIntegrable_windingNumber (y : ℝ) :
    IntervalIntegrable (fun x => (P.windingNumber (Point2D.mk x y) : ℝ)) volume (-M) M := by
  simp_rw [windingNumber_cast]
  exact intervalIntegrable_sum fun i => intervalIntegrable_edgeContribution_mk _ _ y _ _

variable (hM : ∀ i, |(P.vertex i).x| < M ∧ |(P.vertex i).y| < M)
include hM

theorem intervalIntegrable_integral_x : IntervalIntegrable
    (fun y => ∫ x in -M..M, x * (P.windingNumber (Point2D.mk x y) : ℝ)) volume (-M) M := by
  simp_rw [P.integral_x_mul_windingNumber hM]
  exact intervalIntegrable_sum fun i =>
    intervalIntegrable_crossSign_mul _ _
      (g := fun y => (crossX (P.vertex i) (P.vertex (P.next i)) y ^ 2 - (-M) ^ 2) / 2)
      (by unfold crossX; fun_prop) _ _

theorem intervalIntegrable_integral_y : IntervalIntegrable
    (fun y => ∫ x in -M..M, y * (P.windingNumber (Point2D.mk x y) : ℝ)) volume (-M) M := by
  simp_rw [P.integral_y_mul_windingNumber hM]
  exact intervalIntegrable_sum fun i => intervalIntegrable_crossSign_mul _ _
    (g := fun y => y * (crossX (P.vertex i) (P.vertex (P.next i)) y - -M)) (by unfold crossX; fun_prop) _ _

theorem intervalIntegrable_integral_one : IntervalIntegrable
    (fun y => ∫ x in -M..M, (P.windingNumber (Point2D.mk x y) : ℝ)) volume (-M) M := by
  have bx := fun i => abs_lt.mp (hM i).1
  have e : ∀ y, ∫ x in -M..M, (P.windingNumber (Point2D.mk x y) : ℝ) =
      ∑ i, crossSign (P.vertex i) (P.vertex (P.next i)) y *
        (crossX (P.vertex i) (P.vertex (P.next i)) y - -M) := fun y => by
    simp_rw [windingNumber_cast]
    rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_edgeContribution_mk _ _ y _ _]
    exact Finset.sum_congr rfl fun i _ => integral_edgeContribution_mk _ _ y
      (le_min (bx i).1.le (bx _).1.le) (max_le (bx i).2.le (bx _).2.le)
  simp_rw [e]
  exact intervalIntegrable_sum fun i => intervalIntegrable_crossSign_mul _ _
    (g := fun y => crossX (P.vertex i) (P.vertex (P.next i)) y - -M) (by unfold crossX; fun_prop) _ _

end RawPolygon

namespace PolygonWithHoles

variable (P : PolygonWithHoles)

/-- All rings. -/
def allRings : List RawPolygon := P.outer :: P.holes

/-- The winding numbers of all rings together. -/
noncomputable def windingSum (p : Point2D) : ℤ := (P.allRings.map fun r => r.windingNumber p).sum

/-- Twice the area: the shoelace sums of all rings. -/
def signedArea2 : ℝ := (P.allRings.map fun r => r.signedArea2).sum

/-- The centre of mass, with the sums taken ring by ring. -/
noncomputable def centreOfMass : Point2D :=
  Point2D.mk ((P.allRings.map fun r => r.momentX).sum / (3 * P.signedArea2))
    ((P.allRings.map fun r => r.momentY).sum / (3 * P.signedArea2))

/-- **The winding numbers add up to one inside the region and to zero outside.** -/
theorem windingSum_eq_ite (hv : P.Valid) (ho : P.outer.IsCCW) (hh : ∀ h ∈ P.holes, h.IsCW) {p : Point2D}
    (hp : ∀ r ∈ P.allRings, ¬r.OnBoundary p) [Decidable (p ∈ P.region)] :
    P.windingSum p = if p ∈ P.region then 1 else 0 := by
  classical
  have hO := hp P.outer List.mem_cons_self
  have hout := hv.outer_simple.windsZeroOrOne_of_isCCW ho p hO
  have hsum : ∀ l : List RawPolygon, (∀ h ∈ l, h ∈ P.holes) →
      l.Pairwise (fun h₁ h₂ => Disjoint h₁.openRegion h₂.openRegion) →
      (l.map fun r => r.windingNumber p).sum = if ∃ h ∈ l, p ∈ h.openRegion then -1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons h l ih =>
      intro hl hpw
      rw [List.pairwise_cons] at hpw
      rw [List.map_cons, List.sum_cons, ih (fun h' hm => hl h' (List.mem_cons_of_mem _ hm)) hpw.2]
      have hm := hl h List.mem_cons_self
      have hb := hp h (List.mem_cons_of_mem _ hm)
      by_cases hin : p ∈ h.openRegion
      · have hno : ¬∃ h' ∈ l, p ∈ h'.openRegion := fun ⟨h', hm', hp'⟩ =>
          disjoint_left.mp (hpw.1 h' hm') hin hp'
        have hw := ((hv.holes_simple h hm).windingNumber_eq_zero_or_neg_one_of_isCW (hh h hm) hb).resolve_left
          hin.2
        rw [hw, ite_eq_right hno, ite_eq_left ⟨h, List.mem_cons_self, hin⟩]; rfl
      · have hw : h.windingNumber p = 0 := by
          by_contra hw; exact hin ⟨hb, hw⟩
        have e : (∃ h' ∈ h :: l, p ∈ h'.openRegion) ↔ ∃ h' ∈ l, p ∈ h'.openRegion := by
          simp [hin]
        simp only [hw, zero_add, e]
  have hS := hsum P.holes (fun _ h => h) hv.holes_disjoint
  have hreg : p ∈ P.region ↔ P.outer.windingNumber p ≠ 0 ∧ ¬∃ h ∈ P.holes, p ∈ h.openRegion := by
    simp only [region, RawPolygon.region, mem_sdiff, mem_ofPred_eq, hO, false_or, mem_iUnion, exists_prop]
  rw [windingSum, allRings, List.map_cons, List.sum_cons, hS]
  by_cases hin : ∃ h ∈ P.holes, p ∈ h.openRegion
  · have hnr : p ∉ P.region := fun h => (hreg.mp h).2 hin
    obtain ⟨h, hm, hp'⟩ := hin
    have h1 : P.outer.windingNumber p = 1 := hout.resolve_left
      ((hv.holes_inside h hm (h.openRegion_subset_region hp')).resolve_left hO)
    rw [h1, ite_eq_left ⟨h, hm, hp'⟩, ite_eq_right hnr]; rfl
  · rw [ite_eq_right hin, add_zero]
    rcases hout with h0 | h1
    · rw [h0, ite_eq_right fun h => (hreg.mp h).1 h0]
    · rw [h1, ite_eq_left (hreg.mpr ⟨by rw [h1]; exact one_ne_zero, hin⟩)]

variable {M : ℝ} (hM : ∀ r ∈ P.allRings, ∀ i, |(r.vertex i).x| < M ∧ |(r.vertex i).y| < M)
include hM

theorem signedArea2_eq_integral : P.signedArea2 =
    2 * ∫ y in -M..M, ∫ x in -M..M, (P.windingSum (Point2D.mk x y) : ℝ) := by
  have h := (integral_list_sum (M := M) (fun r y x => (r.windingNumber (Point2D.mk x y) : ℝ)) P.allRings
    (fun r _ y => r.intervalIntegrable_windingNumber y)
    fun r hr => r.intervalIntegrable_integral_one (hM r hr)).2.2
  have e : ∀ q, (P.windingSum q : ℝ) = (P.allRings.map fun r => (r.windingNumber q : ℝ)).sum := fun q => by
    rw [windingSum, Int.cast_list_sum, List.map_map]; rfl
  simp_rw [e]
  rw [h, ← List.sum_map_mul_left, signedArea2]
  exact congrArg List.sum (List.map_congr_left fun r hr => r.signedArea2_eq_integral (hM r hr))

theorem momentX_eq_integral : (P.allRings.map fun r => r.momentX).sum =
    6 * ∫ y in -M..M, ∫ x in -M..M, x * (P.windingSum (Point2D.mk x y) : ℝ) := by
  have h := (integral_list_sum (M := M) (fun r y x => x * (r.windingNumber (Point2D.mk x y) : ℝ)) P.allRings
    (fun r _ y => (r.intervalIntegrable_windingNumber y).continuousOn_mul continuousOn_id)
    fun r hr => r.intervalIntegrable_integral_x (hM r hr)).2.2
  have e : ∀ x q, x * (P.windingSum q : ℝ) = (P.allRings.map fun r => x * (r.windingNumber q : ℝ)).sum :=
    fun x q => by rw [windingSum, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]; rfl
  simp_rw [e]
  rw [h, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun r hr => r.momentX_eq_integral (hM r hr))

theorem momentY_eq_integral : (P.allRings.map fun r => r.momentY).sum =
    6 * ∫ y in -M..M, ∫ x in -M..M, y * (P.windingSum (Point2D.mk x y) : ℝ) := by
  have h := (integral_list_sum (M := M) (fun r y x => y * (r.windingNumber (Point2D.mk x y) : ℝ)) P.allRings
    (fun r _ y => (r.intervalIntegrable_windingNumber y).const_mul y)
    fun r hr => r.intervalIntegrable_integral_y (hM r hr)).2.2
  have e : ∀ x q, x * (P.windingSum q : ℝ) = (P.allRings.map fun r => x * (r.windingNumber q : ℝ)).sum :=
    fun x q => by rw [windingSum, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]; rfl
  simp_rw [e]
  rw [h, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun r hr => r.momentY_eq_integral (hM r hr))

variable (hA : P.signedArea2 ≠ 0)
include hA

/-- **The centre of mass times the area is the integral of the position**, east... -/
theorem centreOfMass_x_mul : P.centreOfMass.x * ∫ y in -M..M, ∫ x in -M..M, (P.windingSum (Point2D.mk x y) : ℝ) =
    ∫ y in -M..M, ∫ x in -M..M, x * (P.windingSum (Point2D.mk x y) : ℝ) := by
  have h1 := P.momentX_eq_integral hM
  have h2 := P.signedArea2_eq_integral hM
  rw [centreOfMass, x_mk, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero three_ne_zero hA)]
  linear_combination (∫ y in -M..M, ∫ x in -M..M, (P.windingSum (Point2D.mk x y) : ℝ)) * h1 -
    3 * (∫ y in -M..M, ∫ x in -M..M, x * (P.windingSum (Point2D.mk x y) : ℝ)) * h2

/-- ...and north. -/
theorem centreOfMass_y_mul : P.centreOfMass.y * ∫ y in -M..M, ∫ x in -M..M, (P.windingSum (Point2D.mk x y) : ℝ) =
    ∫ y in -M..M, ∫ x in -M..M, y * (P.windingSum (Point2D.mk x y) : ℝ) := by
  have h1 := P.momentY_eq_integral hM
  have h2 := P.signedArea2_eq_integral hM
  rw [centreOfMass, y_mk, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero three_ne_zero hA)]
  linear_combination (∫ y in -M..M, ∫ x in -M..M, (P.windingSum (Point2D.mk x y) : ℝ)) * h1 -
    3 * (∫ y in -M..M, ∫ x in -M..M, y * (P.windingSum (Point2D.mk x y) : ℝ)) * h2

end PolygonWithHoles

end ComputationalGeometry
