import LeanComputationalGeometry.Segment
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Finite.Lattice

/-!
# The lemma behind plane sweep

A plane sweep for the intersections of segments moves a vertical line from left to right, keeps the segments on it
in the order of their heights, and tests only neighbours. That is enough because two segments that meet are
neighbours just before they do:

* `exists_events_gap`, `adjacent_iff_of_gap`: between two successive events, the abscissae of endpoints and of common
  points, the neighbours stay the same, so that one look after each event is enough;
* `exists_adjacent_before`: **from the last event before a common point of `s` and `t` up to that point, `s` or `t`
  is a neighbour of a segment through it**;
* `adjacent_before`: **if no third segment passes through the point, `s` and `t` themselves are neighbours**;
* `start_of_adjacent_disjoint`: so if no neighbours ever have a common point ahead, any common point is the left end
  of one of its segments (the test of Shamos and Hoey).

The segments are finitely many and not vertical, and two of them have at most one common point. A common point at the
left end of one of the segments is found when that segment is inserted, and is not covered. This is not a
correctness proof for a program with its queue and its tree.
-/

namespace ComputationalGeometry

open Set Point2D

namespace Segment

/-- The abscissae of the points of a segment. -/
def span (s : Segment) : Set ℝ := uIcc s.p.x s.q.x

/-- The height of the line of a segment that is not vertical. -/
noncomputable def height (s : Segment) (x : ℝ) : ℝ :=
  s.p.y + (x - s.p.x) * ((s.q.y - s.p.y) / (s.q.x - s.p.x))

theorem continuous_height (s : Segment) : Continuous s.height := by unfold height; fun_prop

/-- The points of a segment are those of the graph of its height. -/
theorem mem_toSet_iff_height {s : Segment} (hv : s.p.x ≠ s.q.x) {z : Point2D} :
    z ∈ s.toSet ↔ z.x ∈ s.span ∧ z.y = s.height z.x := by
  have hd : s.q.x - s.p.x ≠ 0 := sub_ne_zero.mpr hv.symm
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := s.mem_toSet_iff_exists.mp h
    refine ⟨by simpa [span] using mem_uIcc_of_lerp ht, ?_⟩
    simp only [height, x_add, y_add, x_smul, y_smul]
    field_simp
    ring
  · rintro ⟨h1, h2⟩
    rw [span, ← segment_eq_uIcc, segment_eq_image] at h1
    obtain ⟨t, ht, e⟩ := h1
    simp only [smul_eq_mul] at e
    refine s.mem_toSet_iff_exists.mpr ⟨t, ht, Point2D.ext (by simpa using e) ?_⟩
    simp only [y_add, y_smul]
    rw [h2, ← e, height]
    field_simp
    ring

end Segment

namespace Sweep

open Segment

variable {S : Set Segment} {s t : Segment} {u v x y : ℝ}

/-- The abscissae of endpoints and of common points. -/
def events (S : Set Segment) : Set ℝ :=
  {x | ∃ s ∈ S, x = s.p.x ∨ x = s.q.x} ∪ {x | ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ ∃ z ∈ s.toSet ∩ t.toSet, z.x = x}

/-- On the vertical line at `x`, `t` is the next segment above `s`. -/
def Adjacent (S : Set Segment) (s t : Segment) (x : ℝ) : Prop :=
  x ∈ s.span ∧ x ∈ t.span ∧ s.height x < t.height x ∧
    ∀ r ∈ S, x ∈ r.span → r.height x ≤ s.height x ∨ t.height x ≤ r.height x

/-- There are finitely many events. -/
theorem finite_events (hS : S.Finite) (hm : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s.toSet ∩ t.toSet).Subsingleton) :
    (events S).Finite := by
  refine Finite.union ?_ ?_
  · refine ((hS.image fun s => s.p.x).union (hS.image fun s => s.q.x)).subset ?_
    rintro x ⟨s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h.symm⟩
    · exact Or.inr ⟨s, hs, h.symm⟩
  · refine (hS.biUnion fun s hs => hS.biUnion fun t ht =>
      (show {x | s ≠ t ∧ ∃ z ∈ s.toSet ∩ t.toSet, z.x = x}.Finite from ?_)).subset ?_
    · by_cases h : s = t
      · simp [h]
      · refine ((hm s hs t ht h).finite.image Point2D.x).subset ?_
        rintro x ⟨-, z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    · rintro x ⟨s, hs, t, ht, h⟩
      exact mem_biUnion hs (mem_biUnion ht h)

/-- Before every abscissa that has an event before it there is a last one. -/
theorem exists_events_gap (hf : (events S).Finite) (hx : x ∈ events S) (hxv : x < v) :
    ∃ u ∈ events S, x ≤ u ∧ u < v ∧ ∀ y ∈ Ioo u v, y ∉ events S := by
  obtain ⟨u, ⟨hu, huv⟩, hmax⟩ := exists_max_image (events S ∩ Iio v) id (hf.inter_of_left _) ⟨x, hx, hxv⟩
  exact ⟨u, hu, hmax x ⟨hx, hxv⟩, huv, fun y hy hye => absurd (hmax y ⟨hye, hy.2⟩) (not_le.mpr hy.1)⟩

section Gap

variable (hv : ∀ s ∈ S, s.p.x ≠ s.q.x) (hg : ∀ w ∈ Ioo u v, w ∉ events S)
include hg

/-- Between events no segment begins or ends. -/
theorem Icc_subset_span (hs : s ∈ S) (hx : x ∈ Ioo u v) (hxs : x ∈ s.span) : Icc u v ⊆ s.span := by
  have e1 : min s.p.x s.q.x ∈ events S :=
    Or.inl ⟨s, hs, (min_choice s.p.x s.q.x).imp id id⟩
  have e2 : max s.p.x s.q.x ∈ events S :=
    Or.inl ⟨s, hs, (max_choice s.p.x s.q.x).imp id id⟩
  rw [span, uIcc, mem_Icc] at hxs
  rw [span, uIcc]
  refine Icc_subset_Icc ?_ ?_
  · by_contra h
    exact hg _ ⟨not_le.mp h, hxs.1.trans_lt hx.2⟩ e1
  · by_contra h
    exact hg _ ⟨hx.1.trans_le hxs.2, not_le.mp h⟩ e2

include hv

/-- Between events the heights of two segments are different. -/
theorem height_ne (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (hx : x ∈ Ioo u v) (hxs : x ∈ s.span) (hxt : x ∈ t.span) :
    s.height x ≠ t.height x := fun h =>
  hg x hx (Or.inr ⟨s, hs, t, ht, hst, Point2D.mk x (s.height x),
    ⟨(mem_toSet_iff_height (hv s hs)).mpr ⟨hxs, rfl⟩, (mem_toSet_iff_height (hv t ht)).mpr ⟨hxt, h⟩⟩, rfl⟩)

/-- Between events the order of two segments stays, and at the next event they can at most be level. -/
theorem order_persists (hs : s ∈ S) (ht : t ∈ S) (hx : x ∈ Ioo u v) (hxs : x ∈ s.span) (hxt : x ∈ t.span)
    (h : s.height x < t.height x) :
    (∀ y ∈ Icc u v, s.height y ≤ t.height y) ∧ ∀ y ∈ Ioo u v, s.height y < t.height y := by
  have hst : s ≠ t := by rintro rfl; exact lt_irrefl _ h
  have h1 : ∀ y ∈ Icc u v, s.height y ≤ t.height y := fun y hy => by
    by_contra hc
    push Not at hc
    have hcont : ContinuousOn (fun w => t.height w - s.height w) (uIcc x y) :=
      (t.continuous_height.sub s.continuous_height).continuousOn
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩))
    have hw0' : s.height w = t.height w := by simp only at hw0; linarith
    have hwy : w ≠ y := by rintro rfl; linarith
    have hwI : w ∈ Ioo u v := by
      rcases le_total x y with hxy | hxy
      · rw [uIcc_of_le hxy] at hw
        exact ⟨hx.1.trans_le hw.1, (lt_of_le_of_ne hw.2 hwy).trans_le hy.2⟩
      · rw [uIcc_of_ge hxy] at hw
        exact ⟨hy.1.trans_lt (lt_of_le_of_ne hw.1 hwy.symm), hw.2.trans_lt hx.2⟩
    exact height_ne hv hg hs ht hst hwI (Icc_subset_span hg hs hx hxs ⟨hwI.1.le, hwI.2.le⟩)
      (Icc_subset_span hg ht hx hxt ⟨hwI.1.le, hwI.2.le⟩) hw0'
  refine ⟨h1, fun y hy => lt_of_le_of_ne (h1 y ⟨hy.1.le, hy.2.le⟩) ?_⟩
  exact height_ne hv hg hs ht hst hy (Icc_subset_span hg hs hx hxs ⟨hy.1.le, hy.2.le⟩)
    (Icc_subset_span hg ht hx hxt ⟨hy.1.le, hy.2.le⟩)

/-- **Between events the neighbours stay the same.** -/
theorem adjacent_iff_of_gap (hs : s ∈ S) (ht : t ∈ S) (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v) :
    Adjacent S s t x ↔ Adjacent S s t y := by
  have key : ∀ {x y : ℝ}, x ∈ Ioo u v → y ∈ Ioo u v → Adjacent S s t x → Adjacent S s t y := by
    intro x y hx hy ⟨h1, h2, h3, h4⟩
    have hy' : y ∈ Icc u v := ⟨hy.1.le, hy.2.le⟩
    have hx' : x ∈ Icc u v := ⟨hx.1.le, hx.2.le⟩
    refine ⟨Icc_subset_span hg hs hx h1 hy', Icc_subset_span hg ht hx h2 hy',
      (order_persists hv hg hs ht hx h1 h2 h3).2 y hy, fun r hr hry => ?_⟩
    have hrx := Icc_subset_span hg hr hy hry hx'
    rcases h4 r hr hrx with h | h
    · by_contra hc
      push Not at hc
      have := (order_persists hv hg hs hr hy (Icc_subset_span hg hs hx h1 hy') hry hc.1).2 x hx
      linarith
    · by_contra hc
      push Not at hc
      have := (order_persists hv hg hr ht hy hry (Icc_subset_span hg ht hx h2 hy') hc.2).2 x hx
      linarith
  exact ⟨key hx hy, key hy hx⟩

end Gap

variable (hS : S.Finite) (hv : ∀ s ∈ S, s.p.x ≠ s.q.x)
  (hm : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s.toSet ∩ t.toSet).Subsingleton)
include hS hv hm

/-- **Two segments that meet, or one of them and another through the same point, are neighbours from the last event
before the point up to it.** -/
theorem exists_adjacent_before (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) {z : Point2D} (hzs : z ∈ s.toSet)
    (hzt : z ∈ t.toSet) (hs0 : min s.p.x s.q.x < z.x) (ht0 : min t.p.x t.q.x < z.x) :
    ∃ u ∈ events S, u < z.x ∧ (∀ y ∈ Ioo u z.x, y ∉ events S) ∧
      ∃ s' ∈ S, ∃ t' ∈ S, (s' = s ∨ s' = t) ∧ s' ≠ t' ∧ z ∈ s'.toSet ∧ z ∈ t'.toSet ∧
        ∀ y ∈ Ioo u z.x, Adjacent S s' t' y := by
  have hf := finite_events hS hm
  have ev : ∀ r ∈ S, min r.p.x r.q.x ∈ events S := fun r hr => Or.inl ⟨r, hr, (min_choice r.p.x r.q.x).imp id id⟩
  obtain ⟨u, hu, hmu, huz, hg⟩ := exists_events_gap hf
    (show max (min s.p.x s.q.x) (min t.p.x t.q.x) ∈ events S by
      rcases max_choice (min s.p.x s.q.x) (min t.p.x t.q.x) with h | h <;> rw [h]
      exacts [ev s hs, ev t ht]) (max_lt hs0 ht0)
  refine ⟨u, hu, huz, hg, ?_⟩
  obtain ⟨x, hx⟩ := exists_between huz
  have hx : x ∈ Ioo u z.x := hx
  have sp : ∀ r ∈ S, min r.p.x r.q.x ≤ u → z ∈ r.toSet → x ∈ r.span := fun r hr h hz => by
    have h1 := ((mem_toSet_iff_height (hv r hr)).mp hz).1
    rw [span, uIcc, mem_Icc] at h1 ⊢
    exact ⟨h.trans hx.1.le, hx.2.le.trans h1.2⟩
  have hxs := sp s hs ((le_max_left _ _).trans hmu) hzs
  have hxt := sp t ht ((le_max_right _ _).trans hmu) hzt
  -- the lower one of the two
  have main : ∀ a ∈ S, ∀ b ∈ S, z ∈ a.toSet → z ∈ b.toSet → x ∈ a.span → x ∈ b.span → a.height x < b.height x →
      ∃ t' ∈ S, a ≠ t' ∧ z ∈ t'.toSet ∧ ∀ y ∈ Ioo u z.x, Adjacent S a t' y := by
    intro a ha b hb hza hzb hxa hxb hab
    obtain ⟨t', ⟨ht', hxt', hzt', hlt⟩, hmin⟩ := exists_min_image
      {r | r ∈ S ∧ x ∈ r.span ∧ z ∈ r.toSet ∧ a.height x < r.height x} (fun r => r.height x)
      (hS.subset fun r hr => hr.1) ⟨b, hb, hxb, hzb, hab⟩
    refine ⟨t', ht', by rintro rfl; exact lt_irrefl _ hlt, hzt', fun y hy => ?_⟩
    refine (adjacent_iff_of_gap hv hg ha ht' hx hy).mp ⟨hxa, hxt', hlt, fun r hr hxr => ?_⟩
    by_contra hc
    push Not at hc
    have hzI : z.x ∈ Icc u z.x := ⟨huz.le, le_rfl⟩
    have h1 := (order_persists hv hg ha hr hx hxa hxr hc.1).1 _ hzI
    have h2 := (order_persists hv hg hr ht' hx hxr hxt' hc.2).1 _ hzI
    rw [← ((mem_toSet_iff_height (hv a ha)).mp hza).2] at h1
    rw [← ((mem_toSet_iff_height (hv t' ht')).mp hzt').2] at h2
    have hzr : z ∈ r.toSet := (mem_toSet_iff_height (hv r hr)).mpr
      ⟨Icc_subset_span hg hr hx hxr hzI, le_antisymm h1 h2⟩
    exact absurd (hmin r ⟨hr, hxr, hzr, hc.1⟩) (not_le.mpr hc.2)
  rcases lt_or_gt_of_ne (height_ne hv hg hs ht hst hx hxs hxt) with h | h
  · obtain ⟨t', h1, h2, h3, h4⟩ := main s hs t ht hzs hzt hxs hxt h
    exact ⟨s, hs, t', h1, Or.inl rfl, h2, hzs, h3, h4⟩
  · obtain ⟨t', h1, h2, h3, h4⟩ := main t ht s hs hzt hzs hxt hxs h
    exact ⟨t, ht, t', h1, Or.inr rfl, h2, hzt, h3, h4⟩

/-- **Where no third segment passes through their common point, two segments are neighbours from the last event up to
it.** -/
theorem adjacent_before (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) {z : Point2D} (hzs : z ∈ s.toSet)
    (hzt : z ∈ t.toSet) (hs0 : min s.p.x s.q.x < z.x) (ht0 : min t.p.x t.q.x < z.x)
    (h3 : ∀ r ∈ S, z ∈ r.toSet → r = s ∨ r = t) :
    ∃ u ∈ events S, u < z.x ∧ (∀ y ∈ Ioo u z.x, y ∉ events S) ∧
      ((∀ y ∈ Ioo u z.x, Adjacent S s t y) ∨ ∀ y ∈ Ioo u z.x, Adjacent S t s y) := by
  obtain ⟨u, h1, h2, hg, s', -, t', ht', h4, h5, -, h6, h7⟩ :=
    exists_adjacent_before hS hv hm hs ht hst hzs hzt hs0 ht0
  refine ⟨u, h1, h2, hg, ?_⟩
  rcases h4 with rfl | rfl <;> rcases h3 t' ht' h6 with rfl | rfl
  · exact absurd rfl h5
  · exact Or.inl h7
  · exact Or.inr h7
  · exact absurd rfl h5

/-- **If neighbours never have a common point ahead, segments have common points only where one of them begins.** -/
theorem start_of_adjacent_disjoint
    (h : ∀ x ∉ events S, ∀ s ∈ S, ∀ t ∈ S, Adjacent S s t x → ∀ z ∈ s.toSet ∩ t.toSet, z.x ≤ x)
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) {z : Point2D} (hzs : z ∈ s.toSet) (hzt : z ∈ t.toSet) :
    z.x = min s.p.x s.q.x ∨ z.x = min t.p.x t.q.x := by
  by_contra hc
  push Not at hc
  have lo : ∀ r ∈ S, z ∈ r.toSet → min r.p.x r.q.x ≤ z.x := fun r hr hz => by
    have h1 := ((mem_toSet_iff_height (hv r hr)).mp hz).1
    rw [span, uIcc, mem_Icc] at h1
    exact h1.1
  obtain ⟨u, -, huz, hg, s', hs', t', ht', -, -, hz1, hz2, h7⟩ := exists_adjacent_before hS hv hm hs ht hst hzs hzt
    (lt_of_le_of_ne (lo s hs hzs) hc.1.symm) (lt_of_le_of_ne (lo t ht hzt) hc.2.symm)
  obtain ⟨y, hy⟩ := exists_between huz
  exact absurd (h y (hg y hy) s' hs' t' ht' (h7 y hy) z ⟨hz1, hz2⟩) (not_le.mpr hy.2)

end Sweep

end ComputationalGeometry
