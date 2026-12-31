import LeanComputationalGeometry.BufferNegative
import LeanComputationalGeometry.Polygon.EarClip
import LeanComputationalGeometry.Polygon.Bounded

/-!
# Point in polygon by counting crossings to the left (Hao et al. 2018)

The program walks around all rings once. It stops when the point is on an edge. Otherwise it counts the edges
that cross the horizontal ray to the **left** of the point, and an odd number means inside. An edge counts
when one end is above the point and the other at its height or below.

* `haoHit_iff`: **the program reports the boundary exactly when the point is on an edge.**
* `RawPolygon.odd_haoCount_iff`: off the ring the number of crossings is odd exactly when the winding number
  is. The winding number of this library is counted to the right: together the two sides cancel.
* `RawPolygon.IsSimple.odd_haoCount_iff`: so for a simple ring odd means inside.
* `PolygonWithHoles.odd_haoCount_iff`: **for a valid polygon with holes odd means inside**, with all rings
  counted together. The direction of the rings does not matter.
* `PolygonWithHoles.mem_region_iff_hao`: with the boundary counted as inside, the answer is the closed region.

For rings that run around a point twice the answer differs from the nonzero winding rule: see
`Examples/PointInPolygonHao.lean`.

Reference: J. Hao, J. Sun, Y. Chen, Q. Cai, L. Tan, Optimal Reliable Point-in-Polygon Test and Differential
Coding Boolean Operations on Polygons, Symmetry 10(10), 2018. The conditions below are those of the package
`point-in-polygon-hao`, over the real numbers.
-/

namespace ComputationalGeometry

open Point2D Set

/-! ## One edge -/

/-- The program stops at this edge: the point is on it. -/
def HaoHit (p a b : Point2D) : Prop :=
  if a.y = p.y ∧ b.y = p.y then (b.x ≤ p.x ∧ p.x ≤ a.x) ∨ (a.x ≤ p.x ∧ p.x ≤ b.x)
  else ((p.y ≤ b.y ∧ a.y ≤ p.y) ∨ (b.y ≤ p.y ∧ p.y ≤ a.y)) ∧ orient a b p = 0

open Classical in
/-- The program counts this edge: it passes to the left of the point. -/
noncomputable def haoCross (p a b : Point2D) : ℕ :=
  if (orient a b p < 0 ∧ p.y < b.y ∧ a.y ≤ p.y) ∨ (0 < orient a b p ∧ b.y ≤ p.y ∧ p.y < a.y) then 1 else 0

/-- **The program stops exactly when the point is on the edge.** -/
theorem haoHit_iff (p a b : Point2D) : HaoHit p a b ↔ p ∈ segment ℝ a b := by
  constructor
  · intro h
    unfold HaoHit at h
    split_ifs at h with h0
    · obtain ⟨ha, hb⟩ := h0
      by_cases hab : a.x = b.x
      · have : p = a := Point2D.ext (by rcases h with h | h <;> linarith [h.1, h.2]) ha.symm
        rw [this]; exact left_mem_segment ℝ _ _
      have hd : b.x - a.x ≠ 0 := fun h => hab (by linarith)
      refine ⟨1 - (p.x - a.x) / (b.x - a.x), (p.x - a.x) / (b.x - a.x), ?_, ?_, by ring, ?_⟩
      · rw [show 1 - (p.x - a.x) / (b.x - a.x) = (b.x - p.x) / (b.x - a.x) by field_simp; ring]
        rcases h with h | h
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
      · rcases h with h | h
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
      · apply Point2D.ext
        · simp only [x_add, x_smul]; field_simp; ring
        · simp only [y_add, y_smul, ha, hb]; ring
    · obtain ⟨h, ho⟩ := h
      have hd : b.y - a.y ≠ 0 := fun hd => h0 (by rcases h with h | h <;> constructor <;> linarith [h.1, h.2])
      refine ⟨1 - (p.y - a.y) / (b.y - a.y), (p.y - a.y) / (b.y - a.y), ?_, ?_, by ring, ?_⟩
      · rw [show 1 - (p.y - a.y) / (b.y - a.y) = (b.y - p.y) / (b.y - a.y) by field_simp; ring]
        rcases h with h | h
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases h with h | h
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rw [orient_def] at ho
        apply Point2D.ext
        · simp only [x_add, x_smul]; field_simp; linear_combination ho
        · simp only [y_add, y_smul]; field_simp; ring
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    obtain rfl : s = 1 - t := by linarith
    unfold HaoHit
    split_ifs with h0
    · simp only [x_add, x_smul]
      rcases le_total a.x b.x with h | h
      · right; constructor <;> nlinarith
      · left; constructor <;> nlinarith
    · refine ⟨?_, by simp only [orient_def, x_add, y_add, x_smul, y_smul]; ring⟩
      simp only [y_add, y_smul]
      rcases le_total a.y b.y with h | h
      · left; constructor <;> nlinarith
      · right; constructor <;> nlinarith

/-- Off the edge, crossings to the left and to the right together depend only on the heights of the ends. -/
theorem even_haoCross_add {p a b : Point2D} (h : p ∉ segment ℝ a b) :
    Even ((haoCross p a b : ℤ) + edgeContribution p a b + (atOrBelow p a - atOrBelow p b)) := by
  have ho : ((p.y ≤ b.y ∧ a.y ≤ p.y) ∨ (b.y ≤ p.y ∧ p.y ≤ a.y)) → ¬(a.y = p.y ∧ b.y = p.y) →
      orient a b p ≠ 0 := fun h1 h2 h3 => h ((haoHit_iff p a b).mp (by
    unfold HaoHit; rw [ite_eq_right h2]; exact ⟨h1, h3⟩))
  rcases le_or_gt a.y p.y with h1 | h1 <;> rcases le_or_gt b.y p.y with h2 | h2
  · rw [edgeContribution_of_below h1 h2]
    simp [haoCross, atOrBelow, h1, h2, not_lt.mpr h1, not_lt.mpr h2]
  · have := ho (Or.inl ⟨h2.le, h1⟩) fun h => h2.ne h.2.symm
    rw [edgeContribution_of_up h1 h2]
    rcases this.lt_or_gt with h3 | h3 <;>
      simp [haoCross, atOrBelow, h1, h2, h3, not_le.mpr h2, not_lt.mpr h1, h3.not_gt]
  · have := ho (Or.inr ⟨h2, h1.le⟩) fun h => h1.ne h.1.symm
    rw [edgeContribution_of_down h1 h2]
    rcases this.lt_or_gt with h3 | h3 <;>
      simp [haoCross, atOrBelow, h1, h2, h3, not_le.mpr h1, not_lt.mpr h2, h3.not_gt]
  · rw [edgeContribution_of_above h1 h2]
    simp [haoCross, atOrBelow, not_le.mpr h1, not_le.mpr h2]

/-! ## One ring -/

namespace RawPolygon

variable (P : RawPolygon) {p : Point2D}

/-- The number of crossings of a ring. -/
noncomputable def haoCount (p : Point2D) : ℕ := ∑ i, haoCross p (P.vertex i) (P.vertex (P.next i))

/-- **The program stops exactly for the points on the ring.** -/
theorem exists_haoHit_iff : (∃ i, HaoHit p (P.vertex i) (P.vertex (P.next i))) ↔ P.OnBoundary p :=
  exists_congr fun _ => haoHit_iff _ _ _

/-- **Off the ring, the number of crossings is odd exactly when the winding number is.** -/
theorem odd_haoCount_iff (hp : ¬P.OnBoundary p) : Odd (P.haoCount p) ↔ Odd (P.windingNumber p) := by
  have h0 : ∑ i, (atOrBelow p (P.vertex i) - atOrBelow p (P.vertex (P.next i))) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (finRotate P.n) fun i => atOrBelow p (P.vertex i)).symm
  have h : Even ((P.haoCount p : ℤ) + P.windingNumber p) := by
    have hi : ∀ i, p ∉ segment ℝ (P.vertex i) (P.vertex (P.next i)) := fun i h => hp ⟨i, h⟩
    have := Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero
      fun i (_ : i ∈ Finset.univ) => even_haoCross_add (hi i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, add_zero] at this
    simpa [haoCount, windingNumber] using this
  rw [← Int.odd_coe_nat]
  rw [Int.even_add, ← Int.not_odd_iff_even, ← Int.not_odd_iff_even] at h
  exact not_iff_not.mp h

/-- **For a simple ring an odd number means inside.** -/
theorem IsSimple.odd_haoCount_iff (hP : P.IsSimple) (hp : ¬P.OnBoundary p) :
    Odd (P.haoCount p) ↔ p ∈ P.openRegion := by
  rw [P.odd_haoCount_iff hp, openRegion, mem_ofPred_eq]
  have h := abs_le.mp (hP.abs_windingNumber_le_one hp)
  constructor
  · exact fun ho => ⟨hp, fun h0 => by rw [h0] at ho; exact absurd ho (by decide)⟩
  · rintro ⟨-, h0⟩
    obtain h1 | h1 : P.windingNumber p = 1 ∨ P.windingNumber p = -1 := by omega
    · rw [h1]; decide
    · rw [h1]; decide

/-- The region of a simple ring is the closure of its inside, in either direction. -/
theorem IsSimple.closure_openRegion' (hP : P.IsSimple) : closure P.openRegion = P.region := by
  rcases hP.isCCW_or_isCW with h | h
  · exact hP.closure_openRegion (hP.windsZeroOrOne_of_isCCW h)
  · have := hP.reverse.closure_openRegion
      (hP.reverse.windsZeroOrOne_of_isCCW ((isCCW_reverse_iff P).mpr h))
    rwa [openRegion_reverse, region_reverse] at this

end RawPolygon

/-! ## All rings of a polygon together -/

namespace PolygonWithHoles

variable (P : PolygonWithHoles) {p : Point2D}

/-- The number of crossings of all rings. -/
noncomputable def haoCount (p : Point2D) : ℕ :=
  P.outer.haoCount p + (P.holes.map fun h => h.haoCount p).sum

/-- The point is on one of the rings. -/
def OnRing (p : Point2D) : Prop := P.outer.OnBoundary p ∨ ∃ h ∈ P.holes, h.OnBoundary p

/-- **For a valid polygon with holes an odd number means inside.** Nothing is assumed about the direction of
the rings. -/
theorem odd_haoCount_iff (hv : P.Valid) (hp : ¬P.OnRing p) : Odd (P.haoCount p) ↔ p ∈ P.region := by
  rw [OnRing, not_or, not_exists] at hp
  obtain ⟨hO, hH⟩ := hp
  have hb : ∀ h ∈ P.holes, ¬h.OnBoundary p := fun h hm hh => hH h ⟨hm, hh⟩
  have hsum : ∀ l : List RawPolygon, (∀ h ∈ l, h ∈ P.holes) →
      l.Pairwise (fun h₁ h₂ => Disjoint h₁.openRegion h₂.openRegion) →
      (Odd (l.map fun h => h.haoCount p).sum ↔ ∃ h ∈ l, p ∈ h.openRegion) := by
    intro l
    induction l with
    | nil => simp
    | cons h l ih =>
      intro hl hpw
      rw [List.pairwise_cons] at hpw
      have hm := hl h List.mem_cons_self
      have ih' := ih (fun h' hm => hl h' (List.mem_cons_of_mem _ hm)) hpw.2
      rw [List.map_cons, List.sum_cons, Nat.odd_add, (hv.holes_simple h hm).odd_haoCount_iff _ (hb h hm),
        ← Nat.not_odd_iff_even, ih']
      simp only [List.mem_cons, exists_eq_or_imp]
      by_cases hin : p ∈ h.openRegion
      · have hno : ¬∃ h' ∈ l, p ∈ h'.openRegion := fun ⟨h', hm', hp'⟩ =>
          disjoint_left.mp (hpw.1 h' hm') hin hp'
        exact iff_of_true (iff_of_true hin hno) (Or.inl hin)
      · simp only [hin, false_iff, not_not, false_or]
  have hS := hsum P.holes (fun _ h => h) hv.holes_disjoint
  have hreg : p ∈ P.region ↔ p ∈ P.outer.openRegion ∧ ¬∃ h ∈ P.holes, p ∈ h.openRegion := by
    simp only [region, mem_sdiff, P.outer.mem_region_iff, hO, false_or, mem_iUnion, exists_prop]
  rw [haoCount, Nat.odd_add, hv.outer_simple.odd_haoCount_iff _ hO, ← Nat.not_odd_iff_even, hS, hreg]
  by_cases hin : ∃ h ∈ P.holes, p ∈ h.openRegion
  · obtain ⟨h, hm, hp'⟩ := hin
    have hout : p ∈ P.outer.openRegion := (P.outer.mem_region_iff.mp
      (hv.holes_inside h hm (h.openRegion_subset_region hp'))).resolve_left hO
    exact iff_of_false (fun hh => hh.mp hout ⟨h, hm, hp'⟩) fun hh => hh.2 ⟨h, hm, hp'⟩
  · simp only [hin, not_false_eq_true, iff_true, and_true]

/-- The rings of a valid polygon belong to its region. -/
theorem onRing_subset_region (hv : P.Valid) (hp : P.OnRing p) : p ∈ P.region := by
  rcases hp with hp | ⟨h, hm, hp⟩
  · refine ⟨P.outer.onBoundary_subset_region hp, fun hh => ?_⟩
    obtain ⟨h, hm, hh⟩ := mem_iUnion₂.mp hh
    have hf : p ∈ frontier P.outer.region := hv.outer_simple.frontier_region ▸ hp
    exact hf.2 (interior_maximal (h.openRegion_subset_region.trans (hv.holes_inside h hm))
      h.isOpen_openRegion hh)
  · refine ⟨hv.holes_inside h hm (h.onBoundary_subset_region hp), fun hh => ?_⟩
    obtain ⟨h', hm', hh'⟩ := mem_iUnion₂.mp hh
    by_cases he : h' = h
    · exact hh'.1 (he ▸ hp)
    have hd : Disjoint h.openRegion h'.openRegion := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm'
      have hij : i ≠ j := fun hij => he (by subst hij; rfl)
      have hpw := List.pairwise_iff_getElem.mp hv.holes_disjoint
      rcases hij.lt_or_gt with hlt | hlt
      · exact hpw i j hi hj hlt
      · exact (hpw j i hj hi hlt).symm
    have hc : p ∈ closure h.openRegion :=
      (hv.holes_simple h hm).closure_openRegion' ▸ h.onBoundary_subset_region hp
    exact disjoint_left.mp (hd.closure_left h'.isOpen_openRegion) hc hh'

/-- **With the boundary counted as inside, the program answers for the closed region.** -/
theorem mem_region_iff_hao (hv : P.Valid) : p ∈ P.region ↔ P.OnRing p ∨ Odd (P.haoCount p) := by
  by_cases hp : P.OnRing p
  · exact iff_of_true (P.onRing_subset_region hv hp) (Or.inl hp)
  · rw [P.odd_haoCount_iff hv hp, or_iff_right hp]

end PolygonWithHoles

end ComputationalGeometry
