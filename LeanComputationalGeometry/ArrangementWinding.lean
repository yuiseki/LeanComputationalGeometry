import LeanComputationalGeometry.Arrangement

/-!
# The rings of the boundary describe the region

`Arrangement.lean` joins the kept pieces of the boundary of a set into rings. Here is why these rings are the
right ones.

* `Arrangement.sum_kept_eq_ite`: **around a point off the segments the kept pieces wind once if it is inside
  the set and not at all if it is outside**, for a bounded set.
* `exists_rings_winding_of_frontier_subset`: so there are rings whose winding numbers add up to exactly this.
* `RegionExpr.exists_rings`: in particular for every bounded combination of unions, intersections,
  differences and complements of polygons with holes.

The proof walks along a horizontal line. Where it crosses a piece, the winding number and the membership
change together, and far to the right both are zero.
-/

namespace ComputationalGeometry

open Point2D Set Filter Topology

/-- A function on the line that is constant around every point, except perhaps at the point itself, and zero
far to the right is zero wherever it is constant around a point including it. -/
theorem eq_zero_of_eventually_const {g : ℝ → ℤ} (hg : ∀ x, ∃ c, ∀ᶠ z in 𝓝[≠] x, g z = c)
    (hfar : ∀ᶠ z in atTop, g z = 0) {x : ℝ} (hx : ∃ c, ∀ᶠ z in 𝓝 x, g z = c) : g x = 0 := by
  choose c hc using hg
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).mpr fun x => by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (hc x))
    filter_upwards [Metric.ball_mem_nhds x hε] with z hz
    by_cases hzx : z = x
    · rw [hzx]
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball x ε ∧ w ≠ x :=
      nhdsWithin_le_nhds (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz) (isOpen_ne.mem_nhds hzx))
    obtain ⟨w, hw, hw1, hw2⟩ := ((hc z).and h1).exists
    exact hw.symm.trans (hb w hw1 hw2)
  have h0 : ∀ y, c y = 0 := fun y => by
    obtain ⟨X, hX⟩ := eventually_atTop.mp hfar
    have h1 : ∀ᶠ w in 𝓝[≠] (X + 1), X < w := nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
    obtain ⟨w, hw, hw'⟩ := ((hc (X + 1)).and h1).exists
    rw [hloc.apply_eq_of_preconnectedSpace y (X + 1), ← hw, hX w hw'.le]
  obtain ⟨d, hd⟩ := hx
  obtain ⟨w, hw, hw'⟩ := ((hc x).and (nhdsWithin_le_nhds hd)).exists
  rw [hd.self_of_nhds, ← hw', hw, h0]

/-- Along a horizontal line an edge that does not contain the point counts the same nearby. -/
theorem edgeContribution_eventually_const {a b : Point2D} {x y : ℝ} (h : Point2D.mk x y ∉ segment ℝ a b) :
    ∀ᶠ z in 𝓝 x, edgeContribution (Point2D.mk z y) a b = edgeContribution (Point2D.mk x y) a b := by
  have hc : Tendsto (fun z => Point2D.mk z y) (𝓝 x) (𝓝 (Point2D.mk x y)) := by
    have e : (fun z => Point2D.mk z y) = fun z => z • Point2D.mk 1 0 + Point2D.mk 0 y := by
      funext z; apply Point2D.ext <;> simp
    have : Continuous fun z => Point2D.mk z y := by rw [e]; fun_prop
    exact this.tendsto x
  have h1 := edgeContribution_eventually_eq h
  filter_upwards [hc.eventually h1] with z hz
  rw [hz, h1.self_of_nhds]; rfl

namespace Arrangement

variable {T : Finset Point2D} {E : Finset (Point2D × Point2D)} (h : Arrangement T E) {R : Set Point2D}
  (hfr : ∀ p ∈ frontier R, p ∈ T ∨ ∃ e ∈ E, p ∈ segment ℝ e.1 e.2)
include h

/-- A side cannot be both inside and outside. -/
theorem not_leftIn_and_leftOut {e : Point2D × Point2D} (he : e ∈ E) (h1 : LeftIn R e) : ¬LeftOut R e := by
  intro h2
  have hm : AffineMap.lineMap e.1 e.2 (1 / 2 : ℝ) ∈ openSegment ℝ e.1 e.2 := by
    rw [openSegment_eq_image_lineMap]; exact mem_image_of_mem _ (by norm_num)
  obtain ⟨q, hq, h3, h4⟩ := ((frequently_orient (h.ne e he)
    (orient_eq_zero_of_mem_openSegment hm)).1.and_eventually ((h1 _ hm).and (h2 _ hm))).exists
  exact h4 hq (h3 hq)

include hfr

open Finset Classical in
/-- At a height without ends of pieces: winding number and membership change together. -/
theorem eventually_const_diff {x y : ℝ} (hy : ∀ p ∈ T, p.y ≠ y) :
    (∃ c : ℤ, ∀ᶠ z in 𝓝[≠] x, ∑ e ∈ E with Kept R e, edgeContribution (Point2D.mk z y) e.1 e.2 -
      (if Point2D.mk z y ∈ R then 1 else 0) = c) ∧
    ((∀ e ∈ E, Point2D.mk x y ∉ segment ℝ e.1 e.2) →
      ∃ c : ℤ, ∀ᶠ z in 𝓝 x, ∑ e ∈ E with Kept R e, edgeContribution (Point2D.mk z y) e.1 e.2 -
        (if Point2D.mk z y ∈ R then 1 else 0) = c) := by
  have hc : Tendsto (fun z => Point2D.mk z y) (𝓝 x) (𝓝 (Point2D.mk x y)) := by
    have e : (fun z => Point2D.mk z y) = fun z => z • Point2D.mk 1 0 + Point2D.mk 0 y := by
      funext z; apply Point2D.ext <;> simp
    have : Continuous fun z => Point2D.mk z y := by rw [e]; fun_prop
    exact this.tendsto x
  have hpT : Point2D.mk x y ∉ T := fun hT => hy _ hT rfl
  have off : (∀ e ∈ E, Point2D.mk x y ∉ segment ℝ e.1 e.2) →
      ∃ c : ℤ, ∀ᶠ z in 𝓝 x, ∑ e ∈ E with Kept R e, edgeContribution (Point2D.mk z y) e.1 e.2 -
        (if Point2D.mk z y ∈ R then 1 else 0) = c := fun hno => by
    have hf : Point2D.mk x y ∉ frontier R := fun hf => (hfr _ hf).elim hpT fun ⟨e, he, hs⟩ => hno e he hs
    have hsum : ∀ᶠ z in 𝓝 x, ∀ e ∈ E,
        edgeContribution (Point2D.mk z y) e.1 e.2 = edgeContribution (Point2D.mk x y) e.1 e.2 :=
      (E.eventually_all).mpr fun e he => edgeContribution_eventually_const (hno e he)
    have hmem : ∀ᶠ z in 𝓝 x, (Point2D.mk z y ∈ R ↔ Point2D.mk x y ∈ R) := by
      rcases eventually_of_not_mem_frontier hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · filter_upwards [hc.eventually h2] with z hz using iff_of_true hz h1
      · filter_upwards [hc.eventually h2] with z hz using iff_of_false hz h1
    refine ⟨∑ e ∈ E with Kept R e, edgeContribution (Point2D.mk x y) e.1 e.2 -
      (if Point2D.mk x y ∈ R then 1 else 0), ?_⟩
    filter_upwards [hsum, hmem] with z h1 h2
    rw [Finset.sum_congr rfl fun e he => h1 e (Finset.mem_filter.mp he).1]
    simp only [h2]
  refine ⟨?_, off⟩
  by_cases hno : ∀ e ∈ E, Point2D.mk x y ∉ segment ℝ e.1 e.2
  · obtain ⟨c, hc'⟩ := off hno
    exact ⟨c, nhdsWithin_le_nhds hc'⟩
  push Not at hno
  -- the piece through the point, directed upwards
  obtain ⟨e, he, hs, hup⟩ : ∃ e ∈ E, Point2D.mk x y ∈ openSegment ℝ e.1 e.2 ∧ e.1.y < y ∧ y < e.2.y := by
    obtain ⟨e, he, hs⟩ := hno
    have ho : Point2D.mk x y ∈ openSegment ℝ e.1 e.2 := mem_openSegment_of_ne_left_right
      (fun hh => hpT (hh ▸ h.left_mem e he)) (fun hh => hpT (hh ▸ h.right_mem he)) hs
    have h1 := hy _ (h.left_mem e he)
    have h2 := hy _ (h.right_mem he)
    have ho' := ho
    obtain ⟨s, t, hs0, ht0, hst, hp⟩ := ho'
    have hyy : s * e.1.y + t * e.2.y = y := by simpa using congrArg Point2D.y hp
    obtain rfl : s = 1 - t := by linarith
    rcases h1.lt_or_gt with h1 | h1
    · refine ⟨e, he, ho, h1, ?_⟩
      by_contra hn
      nlinarith [mul_pos hs0 (sub_pos.mpr h1), mul_nonneg ht0.le (sub_nonneg.mpr (not_lt.mp hn))]
    · refine ⟨e.swap, h.swap e he, openSegment_symm ℝ e.1 e.2 ▸ ho, ?_, h1⟩
      by_contra hn
      simp only [Prod.fst_swap, not_lt] at hn
      nlinarith [mul_pos hs0 (sub_pos.mpr h1), mul_nonneg ht0.le (sub_nonneg.mpr hn)]
  have hne : e ≠ e.swap := fun hh => h.ne e he (congrArg Prod.fst hh)
  have hes := h.swap e he
  -- the other pieces
  have hoth : ∀ᶠ z in 𝓝 x, ∀ e' ∈ (E.erase e).erase e.swap,
      edgeContribution (Point2D.mk z y) e'.1 e'.2 = edgeContribution (Point2D.mk x y) e'.1 e'.2 :=
    (Finset.eventually_all _).mpr fun e' he' => by
      obtain ⟨h1, h2, h3⟩ : e' ≠ e.swap ∧ e' ≠ e ∧ e' ∈ E := by simpa using he'
      refine edgeContribution_eventually_const fun hs' => ?_
      have ho : Point2D.mk x y ∈ openSegment ℝ e'.1 e'.2 := mem_openSegment_of_ne_left_right
        (fun hh => hpT (hh ▸ h.left_mem e' h3)) (fun hh => hpT (hh ▸ h.right_mem h3)) hs'
      exact (h.eq_or_swap e he e' h3 _ hs ho).elim h2 h1
  have hsplit : ∀ F : Point2D × Point2D → ℤ, ∑ e' ∈ E with Kept R e', F e' =
      (if Kept R e then F e else 0) + ((if Kept R e.swap then F e.swap else 0) +
        ∑ e' ∈ (E.erase e).erase e.swap, if Kept R e' then F e' else 0) := fun F => by
    rw [Finset.sum_filter, Finset.add_sum_erase (E.erase e) (fun e' => if Kept R e' then F e' else 0)
      (Finset.mem_erase.mpr ⟨hne.symm, hes⟩), Finset.add_sum_erase E (fun e' => if Kept R e' then F e' else 0) he]
  have hor : ∀ z, orient e.1 e.2 (Point2D.mk z y) = (e.2.y - e.1.y) * (x - z) := fun z => by
    have h0 := orient_eq_zero_of_mem_openSegment hs
    simp only [orient_def, x_mk, y_mk] at h0 ⊢
    linear_combination h0
  have hpos : 0 < e.2.y - e.1.y := by linarith [hup.1, hup.2]
  have hcu : ∀ z, edgeContribution (Point2D.mk z y) e.1 e.2 = if z < x then 1 else 0 := fun z => by
    rw [edgeContribution_of_up (p := Point2D.mk z y) hup.1.le hup.2, hor]
    simp only [mul_pos_iff_of_pos_left hpos, sub_pos]
  have hcd : ∀ z, edgeContribution (Point2D.mk z y) e.2 e.1 = -if z < x then 1 else 0 := fun z => by
    rw [edgeContribution_swap, hcu]
  have hs' : Point2D.mk x y ∈ openSegment ℝ e.swap.1 e.swap.2 := openSegment_symm ℝ e.1 e.2 ▸ hs
  have hor' : ∀ z, orient e.swap.1 e.swap.2 (Point2D.mk z y) = (e.2.y - e.1.y) * (z - x) := fun z => by
    rw [Prod.fst_swap, Prod.snd_swap, orient_swap₁₂, hor]; ring
  set K := ∑ e' ∈ (E.erase e).erase e.swap, if Kept R e' then edgeContribution (Point2D.mk x y) e'.1 e'.2 else 0
  have hsum : ∀ᶠ z in 𝓝 x, ∑ e' ∈ E with Kept R e', edgeContribution (Point2D.mk z y) e'.1 e'.2 =
      (if Kept R e then (if z < x then 1 else 0) else 0) +
        ((if Kept R e.swap then -(if z < x then 1 else 0) else 0) + K) := by
    filter_upwards [hoth] with z hz
    rw [hsplit fun e' => edgeContribution (Point2D.mk z y) e'.1 e'.2, Prod.fst_swap, Prod.snd_swap, hcu, hcd]
    congr 2
    exact Finset.sum_congr rfl fun e' he' => by rw [hz e' he']
  have hsub : ∀ {S : Set Point2D}, (∀ᶠ q in 𝓝 (Point2D.mk x y), 0 < orient e.1 e.2 q → q ∈ S) →
      ∀ᶠ z in 𝓝 x, z < x → Point2D.mk z y ∈ S := fun hh => by
    filter_upwards [hc.eventually hh] with z hz hzx
    exact hz (by rw [hor]; exact mul_pos hpos (sub_pos.mpr hzx))
  have hsub' : ∀ {S : Set Point2D}, (∀ᶠ q in 𝓝 (Point2D.mk x y), 0 < orient e.swap.1 e.swap.2 q → q ∈ S) →
      ∀ᶠ z in 𝓝 x, x < z → Point2D.mk z y ∈ S := fun hh => by
    filter_upwards [hc.eventually hh] with z hz hzx
    exact hz (by rw [hor']; exact mul_pos hpos (sub_pos.mpr hzx))
  rcases h.leftIn_or_leftOut hfr he with hl | hl <;> rcases h.leftIn_or_leftOut hfr hes with hr | hr
  · have k1 : ¬Kept R e := fun hk => h.not_leftIn_and_leftOut hes hr hk.2
    have k2 : ¬Kept R e.swap := fun hk => h.not_leftIn_and_leftOut he hl (by simpa [Kept] using hk.2)
    refine ⟨K - 1, eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [hsum, hsub (S := R) (hl _ hs), hsub' (S := R) (hr _ hs')] with z h1 h2 h3 hz
    have : Point2D.mk z y ∈ R := (lt_or_gt_of_ne hz).elim h2 h3
    rw [h1]; simp [k1, k2, this]
  · have k1 : Kept R e := ⟨hl, hr⟩
    have k2 : ¬Kept R e.swap := fun hk => h.not_leftIn_and_leftOut he hl (by simpa [Kept] using hk.2)
    refine ⟨K, eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [hsum, hsub (S := R) (hl _ hs), hsub' (S := Rᶜ) (hr _ hs')] with z h1 h2 h3 hz
    rw [h1]
    rcases lt_or_gt_of_ne hz with hz | hz
    · simp [k1, k2, h2 hz, hz]
    · have : Point2D.mk z y ∉ R := h3 hz
      simp [k1, k2, this, hz.not_gt]
  · have k1 : ¬Kept R e := fun hk => h.not_leftIn_and_leftOut he hk.1 hl
    have k2 : Kept R e.swap := ⟨hr, by simpa using hl⟩
    refine ⟨K - 1, eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [hsum, hsub (S := Rᶜ) (hl _ hs), hsub' (S := R) (hr _ hs')] with z h1 h2 h3 hz
    rw [h1]
    rcases lt_or_gt_of_ne hz with hz | hz
    · have : Point2D.mk z y ∉ R := h2 hz
      simp [k1, k2, this, hz]; ring
    · simp [k1, k2, h3 hz, hz.not_gt]
  · have k1 : ¬Kept R e := fun hk => h.not_leftIn_and_leftOut he hk.1 hl
    have k2 : ¬Kept R e.swap := fun hk => h.not_leftIn_and_leftOut hes hk.1 hr
    refine ⟨K, eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [hsum, hsub (S := Rᶜ) (hl _ hs), hsub' (S := Rᶜ) (hr _ hs')] with z h1 h2 h3 hz
    have : Point2D.mk z y ∉ R := (lt_or_gt_of_ne hz).elim h2 h3
    rw [h1]; simp [k1, k2, this]

open Finset Classical in
/-- **The kept pieces wind once around the points inside and not at all around those outside.** -/
theorem sum_kept_eq_ite (hb : Bornology.IsBounded R) {p : Point2D} (hpT : p ∉ T)
    (hp : ∀ e ∈ E, p ∉ segment ℝ e.1 e.2) :
    ∑ e ∈ E with Kept R e, edgeContribution p e.1 e.2 = if p ∈ R then 1 else 0 := by
  have hf : p ∉ frontier R := fun hf => (hfr _ hf).elim hpT fun ⟨e, he, hs⟩ => hp e he hs
  -- go up a little, to a height without ends
  have hc : Tendsto (fun d => Point2D.mk p.x (p.y + d)) (𝓝 0) (𝓝 p) := by
    have e : (fun d => Point2D.mk p.x (p.y + d)) = fun d => p + d • Point2D.mk 0 1 := by
      funext d; apply Point2D.ext <;> simp
    have : Continuous fun d => Point2D.mk p.x (p.y + d) := by rw [e]; fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ q in 𝓝 p, ∀ e ∈ E, q ∉ segment ℝ e.1 e.2 := (E.eventually_all).mpr fun e he =>
    (isClosed_segment e.1 e.2).isOpen_compl.mem_nhds (hp e he)
  have h2 : ∀ᶠ q in 𝓝 p, (q ∈ R ↔ p ∈ R) := by
    rcases eventually_of_not_mem_frontier hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [h2] with q hq using iff_of_true hq h1
    · filter_upwards [h2] with q hq using iff_of_false hq h1
  have h3 : ∀ᶠ q in 𝓝 p, ∀ e ∈ E, edgeContribution q e.1 e.2 =
      (atOrBelow q e.1 - atOrBelow q e.2) * crossRight p e.1 e.2 :=
    (E.eventually_all).mpr fun e he => edgeContribution_eventually_eq (hp e he)
  have h4 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ a ∈ T, a.y ≠ p.y + d ∧
      atOrBelow (Point2D.mk p.x (p.y + d)) a = atOrBelow p a := (T.eventually_all).mpr fun a _ => by
    rcases le_or_gt a.y p.y with ha | ha
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hd' : (0 : ℝ) < d := hd
      exact ⟨by linarith, by simp [atOrBelow, ha, show a.y ≤ p.y + d by linarith]⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha)] with d hd
      exact ⟨by linarith [hd.2], by
        simp [atOrBelow, not_le.mpr ha, not_le.mpr (show p.y + d < a.y by linarith [hd.2])]⟩
  obtain ⟨d, ⟨⟨g1, g2⟩, g3⟩, g4⟩ := ((((hc.eventually h1).and (hc.eventually h2)).and
    (hc.eventually h3)).filter_mono nhdsWithin_le_nhds |>.and h4).exists
  have hsame : ∀ e ∈ E, edgeContribution p e.1 e.2 =
      edgeContribution (Point2D.mk p.x (p.y + d)) e.1 e.2 := fun e he => by
    rw [g3 e he, h3.self_of_nhds e he, (g4 _ (h.left_mem e he)).2, (g4 _ (h.right_mem he)).2]
  rw [Finset.sum_congr rfl fun e he => hsame e (Finset.mem_filter.mp he).1]
  have hy : ∀ q ∈ T, q.y ≠ p.y + d := fun q hq => (g4 q hq).1
  have hfar : ∀ᶠ z in atTop, ∑ e ∈ E with Kept R e, edgeContribution (Point2D.mk z (p.y + d)) e.1 e.2 -
      (if Point2D.mk z (p.y + d) ∈ R then 1 else 0) = 0 := by
    obtain ⟨C, hC⟩ := hb.subset_closedBall 0
    have hT' : ∀ᶠ z in atTop, ∀ q ∈ T, q.x < z := (T.eventually_all).mpr fun q _ => eventually_gt_atTop q.x
    filter_upwards [hT', eventually_gt_atTop C, eventually_gt_atTop 0] with z hz hzC hz0
    have hnR : Point2D.mk z (p.y + d) ∉ R := fun hh => by
      have := hC hh
      rw [Metric.mem_closedBall, dist_zero_eq] at this
      have h5 : z ≤ Real.sqrt ((Point2D.mk z (p.y + d)).x ^ 2 + (Point2D.mk z (p.y + d)).y ^ 2) :=
        Real.le_sqrt_of_sq_le (by simp only [x_mk, y_mk]; nlinarith [sq_nonneg (p.y + d)])
      linarith
    rw [Finset.sum_eq_zero fun e he => ?_]
    · simp [hnR]
    · have he' := (Finset.mem_filter.mp he).1
      exact edgeContribution_of_right (hz _ (h.left_mem e he')) (hz _ (h.right_mem he'))
  have := eq_zero_of_eventually_const (fun x => (h.eventually_const_diff hfr (x := x) hy).1) hfar
    ((h.eventually_const_diff hfr (x := p.x) hy).2 g1)
  simp only [g2] at this
  linarith

end Arrangement

open Finset Classical in
/-- **A bounded set drawn with finitely many segments is described by rings**: their winding numbers add up to
one inside and to zero outside. -/
theorem exists_rings_winding_of_frontier_subset (S : Finset (Point2D × Point2D)) {R : Set Point2D}
    (hR : frontier R ⊆ ⋃ s ∈ S, segment ℝ s.1 s.2) (hb : Bornology.IsBounded R) :
    ∃ Ps : List RawPolygon, ∀ p ∉ ⋃ s ∈ S, segment ℝ s.1 s.2,
      (Ps.map fun P => P.windingNumber p).sum = if p ∈ R then 1 else 0 := by
  obtain ⟨T, E, hA, hT, hcov, hsub⟩ := exists_arrangement S
  have hfr : ∀ p ∈ frontier R, p ∈ T ∨ ∃ e ∈ E, p ∈ segment ℝ e.1 e.2 := fun p hp => by
    obtain ⟨s, hs, hp'⟩ := mem_iUnion₂.mp (hR hp)
    exact (hcov s hs p hp').imp_right fun ⟨e, he, h⟩ => ⟨e, he, openSegment_subset_segment ℝ _ _ h⟩
  obtain ⟨Ps, hPs⟩ := hA.exists_rings_kept hfr
  refine ⟨Ps, fun p hp => ?_⟩
  rw [← hA.sum_kept_eq_ite hfr hb (fun h => hp ?_) fun e he h => hp ?_]
  · exact (hPs ℤ (edgeContribution p)).symm
  · obtain ⟨s, hs, hs'⟩ := hT p h
    exact mem_iUnion₂.mpr ⟨s, hs, hs'⟩
  · obtain ⟨s, hs, hs'⟩ := hsub e he
    exact mem_iUnion₂.mpr ⟨s, hs, hs' h⟩

open Finset Classical in
/-- **The result of any bounded overlay is described by rings.** -/
theorem RegionExpr.exists_rings (e : RegionExpr) (hb : Bornology.IsBounded e.toSet) :
    ∃ Ps : List RawPolygon, ∀ p ∉ e.onEdges,
      (Ps.map fun P => P.windingNumber p).sum = if p ∈ e.toSet then 1 else 0 := by
  let S : Finset (Point2D × Point2D) := e.rings.toFinset.biUnion fun r =>
    Finset.univ.image fun i => ((toRawPolygon r).vertex i, (toRawPolygon r).vertex ((toRawPolygon r).next i))
  have hS : e.onEdges = ⋃ s ∈ S, segment ℝ s.1 s.2 := by
    ext p
    simp only [mem_iUnion, exists_prop, S, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, i, hi⟩
      exact ⟨_, ⟨r, hr, i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨r, hr, i, rfl⟩, hi⟩
      exact ⟨r, hr, i, hi⟩
  rw [hS]
  exact exists_rings_winding_of_frontier_subset S (hS ▸ e.frontier_toSet_subset) hb

end ComputationalGeometry
