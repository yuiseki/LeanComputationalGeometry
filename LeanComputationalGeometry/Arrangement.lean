import LeanComputationalGeometry.OverlayRings
import LeanComputationalGeometry.OverlayShared

/-!
# Cutting segments where they meet, and the boundary of anything drawn with them

Take finitely many segments, which may cross, touch and lie on each other. Cut them wherever two of them meet.

* `exists_arrangement`: the pieces cover the segments and meet only at their ends.
* `Arrangement.leftIn_or_leftOut`: for a set whose boundary lies on the segments, **each side of a piece is
  entirely inside or entirely outside**.
* `Arrangement.card_arrive_eq_card_depart`: keep the pieces with the inside only on the left. **At every
  point as many of them arrive as depart.**
* `exists_rings_of_frontier_subset`: **so they can be joined into rings, using each exactly once**.

No general position is assumed. With `RegionExpr.frontier_toSet_subset` this covers every combination of
unions, intersections, differences and complements of polygons with holes. A piece with the inside on both
sides, such as the common side of two squares in their union, is dropped, and so is one with the outside on
both sides, such as the same side in their intersection.
-/

namespace ComputationalGeometry

open Point2D Set Filter Topology Real

/-- Pieces, each in both directions, that meet only at their ends; the ends are among the points `T`. -/
structure Arrangement (T : Finset Point2D) (E : Finset (Point2D × Point2D)) : Prop where
  ne : ∀ e ∈ E, e.1 ≠ e.2
  swap : ∀ e ∈ E, e.swap ∈ E
  left_mem : ∀ e ∈ E, e.1 ∈ T
  avoid : ∀ e ∈ E, ∀ p ∈ T, p ∉ openSegment ℝ e.1 e.2
  eq_or_swap : ∀ e ∈ E, ∀ e' ∈ E, ∀ p, p ∈ openSegment ℝ e.1 e.2 → p ∈ openSegment ℝ e'.1 e'.2 →
    e' = e ∨ e' = e.swap

/-- Near every inner point of the piece, its left side belongs to `R`. -/
def LeftIn (R : Set Point2D) (e : Point2D × Point2D) : Prop :=
  ∀ p ∈ openSegment ℝ e.1 e.2, ∀ᶠ q in 𝓝 p, 0 < orient e.1 e.2 q → q ∈ R

/-- Near every inner point of the piece, its left side is outside `R`. -/
def LeftOut (R : Set Point2D) (e : Point2D × Point2D) : Prop :=
  ∀ p ∈ openSegment ℝ e.1 e.2, ∀ᶠ q in 𝓝 p, 0 < orient e.1 e.2 q → q ∉ R

/-- The inside is on the left and the outside on the right. -/
def Kept (R : Set Point2D) (e : Point2D × Point2D) : Prop := LeftIn R e ∧ LeftOut R e.swap

theorem convex_strictLeft (a b : Point2D) : Convex ℝ {q | 0 < orient a b q} := by
  intro p hp q hq s t hs ht hst
  obtain rfl : s = 1 - t := by linarith
  have e : orient a b ((1 - t) • p + t • q) = (1 - t) * orient a b p + t * orient a b q := by
    simp only [orient_def, x_add, y_add, x_smul, y_smul]; ring
  simp only [mem_ofPred_eq] at *
  rw [e]
  rcases hs.eq_or_lt with h | h
  · rw [← h]; have : t = 1 := by linarith
    subst this; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg ht hq.le)

namespace Arrangement

variable {T : Finset Point2D} {E : Finset (Point2D × Point2D)} (h : Arrangement T E) {R : Set Point2D}
include h

theorem right_mem {e : Point2D × Point2D} (he : e ∈ E) : e.2 ∈ T := h.left_mem _ (h.swap e he)

/-- Near an inner point of a piece there is nothing but this piece. -/
theorem eventually_only {e : Point2D × Point2D} (he : e ∈ E) {p : Point2D}
    (hp : p ∈ openSegment ℝ e.1 e.2) :
    ∀ᶠ q in 𝓝 p, q ∉ T ∧ ∀ e' ∈ E, q ∈ segment ℝ e'.1 e'.2 → q ∈ segment ℝ e.1 e.2 := by
  refine Eventually.and ?_ ((E.eventually_all).mpr fun e' he' => ?_)
  · exact T.finite_toSet.isClosed.isOpen_compl.mem_nhds fun hT => h.avoid e he p hT hp
  · by_cases hp' : p ∈ segment ℝ e'.1 e'.2
    · have ho : p ∈ openSegment ℝ e'.1 e'.2 := mem_openSegment_of_ne_left_right
        (fun hh => h.avoid e he _ (h.left_mem e' he') (hh ▸ hp))
        (fun hh => h.avoid e he _ (h.right_mem he') (hh ▸ hp)) hp'
      refine Eventually.of_forall fun q hq => ?_
      rcases h.eq_or_swap e he e' he' p hp ho with rfl | rfl
      · exact hq
      · exact segment_symm ℝ e.2 e.1 ▸ hq
    · filter_upwards [(isClosed_segment e'.1 e'.2).isOpen_compl.mem_nhds hp'] with q hq hq'
      exact absurd hq' hq

variable (hfr : ∀ p ∈ frontier R, p ∈ T ∨ ∃ e ∈ E, p ∈ segment ℝ e.1 e.2)
include hfr

/-- **Each side of a piece is entirely inside or entirely outside.** -/
theorem leftIn_or_leftOut {e : Point2D × Point2D} (he : e ∈ E) : LeftIn R e ∨ LeftOut R e := by
  have hloc : ∀ p ∈ openSegment ℝ e.1 e.2, (∀ᶠ q in 𝓝 p, 0 < orient e.1 e.2 q → q ∈ R) ∨
      ∀ᶠ q in 𝓝 p, 0 < orient e.1 e.2 q → q ∉ R := fun p hp => by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (h.eventually_only he hp)
    have hd : Disjoint (Metric.ball p ε ∩ {q | 0 < orient e.1 e.2 q}) (frontier R) := by
      refine disjoint_left.mpr fun q ⟨hq, hq'⟩ hf => ?_
      have hs : q ∈ segment ℝ e.1 e.2 := by
        rcases hfr q hf with hT | ⟨e', he', hs⟩
        · exact absurd hT (hb q hq).1
        · exact (hb q hq).2 e' he' hs
      obtain ⟨s, t, -, -, hst, rfl⟩ := hs
      obtain rfl : s = 1 - t := by linarith
      have : orient e.1 e.2 ((1 - t) • e.1 + t • e.2) = 0 := by
        simp only [orient_def, x_add, y_add, x_smul, y_smul]; ring
      rw [mem_ofPred_eq, this] at hq'
      exact lt_irrefl _ hq'
    rcases subset_or_disjoint_of_frontier
      (((convex_ball p ε).inter (convex_strictLeft e.1 e.2)).isPreconnected) hd with hs | hs
    · exact Or.inl (mem_of_superset (Metric.ball_mem_nhds p hε) fun q hq hq' => hs ⟨hq, hq'⟩)
    · exact Or.inr (mem_of_superset (Metric.ball_mem_nhds p hε)
        fun q hq hq' => disjoint_left.mp hs ⟨hq, hq'⟩)
  have o1 : IsOpen {p | ∀ᶠ q in 𝓝 p, 0 < orient e.1 e.2 q → q ∈ R} := isOpen_setOfPred_eventually_nhds
  have o2 : IsOpen {p | ∀ᶠ q in 𝓝 p, 0 < orient e.1 e.2 q → q ∉ R} := isOpen_setOfPred_eventually_nhds
  by_contra hn
  simp only [LeftIn, LeftOut, not_or, not_forall] at hn
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hn
  obtain ⟨x, hx, h1, h2⟩ := (convex_openSegment e.1 e.2).isPreconnected _ _ o1 o2 hloc
    ⟨q, hq, (hloc q hq).resolve_right hq'⟩ ⟨p, hp, (hloc p hp).resolve_left hp'⟩
  obtain ⟨y, hy, h3, h4⟩ := ((frequently_orient (h.ne e he)
    (orient_eq_zero_of_mem_openSegment hx)).1.and_eventually (h1.and h2)).exists
  exact h4 hy (h3 hy)

open Finset Classical in
/-- **At every point as many of the kept pieces arrive as depart.** -/
theorem card_arrive_eq_card_depart (v : Point2D) :
    #{e ∈ E | Kept R e ∧ e.2 = v} = #{e ∈ E | Kept R e ∧ e.1 = v} := by
  set I : Finset (Point2D × Point2D) := {e ∈ E | e.1 = v} with hI
  have memI : ∀ e, e ∈ I ↔ e ∈ E ∧ e.1 = v := fun e => by simp [hI]
  -- turn the arriving pieces around
  have c0 : #{e ∈ E | Kept R e ∧ e.2 = v} = #{e ∈ I | Kept R e.swap} := by
    refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun e _ e' _ hh => Prod.swap_injective hh)
      fun e he => ⟨e.swap, ?_, Prod.swap_swap e⟩
    · simp only [Finset.mem_filter] at he ⊢
      exact ⟨(memI _).mpr ⟨h.swap e he.1, he.2.2⟩, by rw [Prod.swap_swap]; exact he.2.1⟩
    · simp only [Finset.mem_filter] at he ⊢
      have := (memI _).mp he.1
      exact ⟨h.swap e this.1, he.2, this.2⟩
  have c0' : #{e ∈ E | Kept R e ∧ e.1 = v} = #{e ∈ I | Kept R e} := by
    congr 1; ext e; simp only [Finset.mem_filter, memI]; tauto
  rw [c0, c0']
  rcases I.eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
  · simp [h0]
  have hvT : v ∈ T := ((memI e₀).mp he₀).2 ▸ h.left_mem e₀ ((memI e₀).mp he₀).1
  choose α hα hpol using fun e : Point2D × Point2D => exists_angle v e.2
  set L : Point2D × Point2D → ℝ := fun e => dist e.2 v
  have hL : ∀ e ∈ I, 0 < L e := fun e he =>
    dist_pos.mpr (((memI e).mp he).2 ▸ (h.ne e ((memI e).mp he).1).symm)
  have hseg : ∀ e ∈ I, segment ℝ e.1 e.2 = segment ℝ v (v + polar (L e) (α e)) ∧
      openSegment ℝ e.1 e.2 = openSegment ℝ v (v + polar (L e) (α e)) := fun e he => by
    rw [← hpol, ((memI e).mp he).2]; exact ⟨rfl, rfl⟩
  have hinj : ∀ e ∈ I, ∀ e' ∈ I, α e = α e' → e = e' := fun e he e' he' hh => by
    have hm : 0 < min (L e) (L e') := lt_min (hL e he) (hL e' he')
    have m1 : v + polar (min (L e) (L e') / 2) (α e) ∈ openSegment ℝ e.1 e.2 := by
      rw [(hseg e he).2]
      exact mem_openSegment_polar (by positivity) (by linarith [min_le_left (L e) (L e')])
    have m2 : v + polar (min (L e) (L e') / 2) (α e) ∈ openSegment ℝ e'.1 e'.2 := by
      rw [(hseg e' he').2, hh]
      exact mem_openSegment_polar (by positivity) (by linarith [min_le_right (L e) (L e')])
    obtain ⟨hE, hv⟩ := (memI e).mp he
    obtain ⟨hE', hv'⟩ := (memI e').mp he'
    rcases h.eq_or_swap e hE e' hE' _ m1 m2 with hh | hh
    · exact hh.symm
    · exact absurd (hv.trans (hv'.symm.trans (congrArg Prod.fst hh))) (h.ne e hE)
  set A := I.image α
  let θ : Fin #A → ℝ := A.orderEmbOfFin rfl
  have hθ : StrictMono θ := (A.orderEmbOfFin rfl).strictMono
  have hθI : ∀ k, ∃ e ∈ I, α e = θ k := fun k => mem_image.mp (A.orderEmbOfFin_mem rfl k)
  have hIθ : ∀ e ∈ I, ∃ k, θ k = α e := fun e he => by
    have : α e ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem α he
    exact this
  have hturn : ∀ i j, θ i < θ j + 2 * π := fun i j => by
    obtain ⟨e, -, hh⟩ := hθI i
    obtain ⟨e', -, hh'⟩ := hθI j
    rw [← hh, ← hh']; linarith [(hα e).2, (hα e').1]
  -- a small distance
  obtain ⟨ε, ⟨hεT, hε⟩, hε0⟩ : ∃ ε : ℝ, ((∀ p ∈ T, p ≠ v → ε ≤ dist p v) ∧ ∀ e ∈ E,
      (e ∈ I → ε ≤ L e) ∧ (v ∉ segment ℝ e.1 e.2 → ∀ p ∈ segment ℝ e.1 e.2, ε ≤ dist p v)) ∧
      0 < ε := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and (Eventually.and
      ((T.eventually_all).mpr fun p _ => ?_) ((E.eventually_all).mpr fun e _ => Eventually.and ?_ ?_))
      self_mem_nhdsWithin)
    · by_cases hpv : p = v
      · exact Eventually.of_forall fun _ hh => absurd hpv hh
      · filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hpv)] with x hx _ using hx.2.le
    · by_cases he : e ∈ I
      · filter_upwards [Ioo_mem_nhdsGT (hL e he)] with x hx _ using hx.2.le
      · exact Eventually.of_forall fun _ hh => absurd hh he
    · by_cases hvs : v ∈ segment ℝ e.1 e.2
      · exact Eventually.of_forall fun _ hh => absurd hvs hh
      · have hpos := ((isClosed_segment e.1 e.2).notMem_iff_infDist_pos
          ⟨_, left_mem_segment ℝ _ _⟩).mp hvs
        filter_upwards [Ioo_mem_nhdsGT hpos] with x hx _ p hp
        exact hx.2.le.trans (by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hp)
  have hR : ∀ p ∈ frontier R, p ≠ v → dist p v < ε → ∃ k, p ∈ rayPiece θ v ε k :=
      fun p hp hpv hd => by
    obtain ⟨e, he, hs⟩ : ∃ e ∈ I, p ∈ segment ℝ e.1 e.2 := by
      rcases hfr p hp with hT | ⟨e, he, hs⟩
      · exact absurd (hεT p hT hpv) (not_le.mpr hd)
      · have hv : v ∈ segment ℝ e.1 e.2 := by
          by_contra hh; exact absurd ((hε e he).2 hh p hs) (not_le.mpr hd)
        by_cases h1 : e.1 = v
        · exact ⟨e, (memI e).mpr ⟨he, h1⟩, hs⟩
        by_cases h2 : e.2 = v
        · exact ⟨e.swap, (memI _).mpr ⟨h.swap e he, h2⟩, segment_symm ℝ e.1 e.2 ▸ hs⟩
        · exact absurd (mem_openSegment_of_ne_left_right h1 h2 hv) (h.avoid e he v hvT)
    obtain ⟨k, hk⟩ := hIθ e he
    rw [(hseg e he).1] at hs
    exact ⟨k, dist p v, ⟨dist_pos.mpr hpv, hd⟩, by
      simp only; rw [hk]; exact (mem_segment_polar (hL e he).le hs).symm⟩
  have hnon := fun i => sector_nonempty (v := v) hθ hturn hε0 i
  have full : ∀ j q, q ∈ sector θ v ε j → q ∈ R → sector θ v ε j ⊆ R := fun j q hq hqR =>
    (sector_subset_or_disjoint hθ hturn hR j).resolve_right fun hh => Set.disjoint_left.mp hh hq hqR
  have empty : ∀ j q, q ∈ sector θ v ε j → q ∉ R → Disjoint (sector θ v ε j) R := fun j q hq hqR =>
    (sector_subset_or_disjoint hθ hturn hR j).resolve_left fun hh => hqR (hh hq)
  -- what the piece on the ray after sector `i` says about the two sectors
  have key : ∀ i, ∀ e ∈ I, α e = θ (finRotate _ i) →
      ((LeftIn R e → sector θ v ε (finRotate _ i) ⊆ R) ∧
        (LeftOut R e → Disjoint (sector θ v ε (finRotate _ i)) R)) ∧
      ((LeftIn R e.swap → sector θ v ε i ⊆ R) ∧
        (LeftOut R e.swap → Disjoint (sector θ v ε i) R)) := fun i e he hk => by
    obtain ⟨hE, hv⟩ := (memI e).mp he
    have hr0 : 0 < ε / 2 := by positivity
    have hr1 : ε / 2 < ε := by linarith
    have hrL : ε / 2 < L e := hr1.trans_le ((hε e hE).1 he)
    have hp : v + polar (ε / 2) (α e) ∈ openSegment ℝ e.1 e.2 := by
      rw [(hseg e he).2]; exact mem_openSegment_polar hr0 hrL
    have hp' : v + polar (ε / 2) (α e) ∈ openSegment ℝ e.swap.1 e.swap.2 :=
      openSegment_symm ℝ e.1 e.2 ▸ hp
    have hc : Tendsto (fun t => v + polar (ε / 2) t) (𝓝 (α e)) (𝓝 (v + polar (ε / 2) (α e))) :=
      (continuous_const.add (continuous_polar _)).tendsto _
    have hpi := pi_pos
    have hLp : 0 < L e * (ε / 2) := mul_pos (hL e he) hr0
    have left : ∀ {S : Set Point2D}, (∀ᶠ q in 𝓝 (v + polar (ε / 2) (α e)),
        0 < orient e.1 e.2 q → q ∈ S) → ∃ q ∈ sector θ v ε (finRotate _ i), q ∈ S := fun hs => by
      obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((((hc.eventually hs).filter_mono nhdsWithin_le_nhds).and
        (hk ▸ eventually_mem_sector_after hθ hturn v hr0 hr1 (finRotate _ i))).and
        (Ioo_mem_nhdsGT (show α e < α e + π by linarith))).exists
      refine ⟨_, ht2, ht1 ?_⟩
      rw [hv, hpol e, orient_polar]
      exact mul_pos hLp (sin_pos_of_pos_of_lt_pi (by linarith [ht3.1]) (by linarith [ht3.2]))
    have right : ∀ {S : Set Point2D}, (∀ᶠ q in 𝓝 (v + polar (ε / 2) (α e)),
        0 < orient e.swap.1 e.swap.2 q → q ∈ S) → ∃ q ∈ sector θ v ε i, q ∈ S := fun hs => by
      obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((((hc.eventually hs).filter_mono nhdsWithin_le_nhds).and
        (hk ▸ eventually_mem_sector_before hθ hturn v hr0 hr1 i)).and
        (Ioo_mem_nhdsLT (show α e - π < α e by linarith))).exists
      refine ⟨_, hu2, hu1 ?_⟩
      rw [Prod.fst_swap, Prod.snd_swap, orient_swap₁₂, hv, hpol e, orient_polar, neg_pos]
      exact mul_neg_of_pos_of_neg hLp (sin_neg_of_neg_of_neg_pi_lt (by linarith [hu3.2])
        (by linarith [hu3.1]))
    refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, ⟨fun hh => ?_, fun hh => ?_⟩⟩
    · obtain ⟨q, hq, hq'⟩ := left (S := R) (hh _ hp); exact full _ q hq hq'
    · obtain ⟨q, hq, hq'⟩ := left (S := Rᶜ) (hh _ hp); exact empty _ q hq hq'
    · obtain ⟨q, hq, hq'⟩ := right (S := R) (hh _ hp'); exact full _ q hq hq'
    · obtain ⟨q, hq, hq'⟩ := right (S := Rᶜ) (hh _ hp'); exact empty _ q hq hq'
  have excl : ∀ i, sector θ v ε i ⊆ R → ¬Disjoint (sector θ v ε i) R := fun i h1 h2 => by
    obtain ⟨x, hx⟩ := hnon i
    exact Set.disjoint_left.mp h2 hx (h1 hx)
  have hidx : ∀ e ∈ I, ∃ i, α e = θ (finRotate _ i) := fun e he => by
    obtain ⟨k, hk⟩ := hIθ e he
    exact ⟨(finRotate _).symm k, by rw [Equiv.apply_symm_apply, hk]⟩
  have : Nonempty (Fin #A) := ⟨(hIθ e₀ he₀).choose⟩
  choose! idx hidx using hidx
  have hidx_inj : ∀ e ∈ I, ∀ e' ∈ I, idx e = idx e' → e = e' := fun e he e' he' hh =>
    hinj e he e' he' (by rw [hidx e he, hidx e' he', hh])
  have hidx_eq : ∀ i, ∀ e ∈ I, α e = θ (finRotate _ i) → idx e = i := fun i e he hk =>
    (finRotate _).injective (hθ.injective ((hidx e he).symm.trans hk))
  have c1 : #{e ∈ I | Kept R e} =
      #{i | Disjoint (sector θ v ε i) R ∧ sector θ v ε (finRotate _ i) ⊆ R} := by
    refine card_bij (fun e _ => idx e) (fun e he => ?_)
      (fun e he e' he' => hidx_inj e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1)
      fun i hi => ?_
    · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp he
      have := key _ e hm (hidx e hm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.2 hk.2, this.1.1 hk.1⟩
    · obtain ⟨e, he, hk⟩ := hθI (finRotate _ i)
      have hi' : Disjoint (sector θ v ε i) R ∧ sector θ v ε (finRotate _ i) ⊆ R := by simpa using hi
      have hE := ((memI e).mp he).1
      refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_, ?_⟩, hidx_eq i e he hk⟩
      · exact (h.leftIn_or_leftOut hfr hE).resolve_right fun hh => excl _ hi'.2 ((key i e he hk).1.2 hh)
      · exact (h.leftIn_or_leftOut hfr (h.swap e hE)).resolve_left
          fun hh => excl _ ((key i e he hk).2.1 hh) hi'.1
  have c2 : #{e ∈ I | Kept R e.swap} =
      #{i | sector θ v ε i ⊆ R ∧ Disjoint (sector θ v ε (finRotate _ i)) R} := by
    refine card_bij (fun e _ => idx e) (fun e he => ?_)
      (fun e he e' he' => hidx_inj e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1)
      fun i hi => ?_
    · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp he
      have := key _ e hm (hidx e hm)
      have h2 : LeftOut R e := by simpa [Kept] using hk.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1 hk.1, this.1.2 h2⟩
    · obtain ⟨e, he, hk⟩ := hθI (finRotate _ i)
      have hi' : sector θ v ε i ⊆ R ∧ Disjoint (sector θ v ε (finRotate _ i)) R := by simpa using hi
      have hE := ((memI e).mp he).1
      refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_, ?_⟩, hidx_eq i e he hk⟩
      · exact (h.leftIn_or_leftOut hfr (h.swap e hE)).resolve_right
          fun hh => excl _ hi'.1 ((key i e he hk).2.2 hh)
      · rw [Prod.swap_swap]
        exact (h.leftIn_or_leftOut hfr hE).resolve_left fun hh => excl _ ((key i e he hk).1.1 hh) hi'.2
  rw [c1, c2]
  exact (card_depart_eq_card_arrive hθ hturn hR hε0).symm

open Finset Classical in
/-- The kept pieces can be joined into rings. -/
theorem exists_rings_kept : ∃ Ps : List RawPolygon,
    ∀ (M : Type*) [AddCommMonoid M] (f : Point2D → Point2D → M),
      ∑ e ∈ E with Kept R e, f e.1 e.2 =
        (Ps.map fun P => ∑ i, f (P.vertex i) (P.vertex (P.next i))).sum := by
  obtain ⟨Ps, hPs⟩ := exists_rings (E := {e // e ∈ E.filter (Kept R)}) (src := fun e => e.1.1)
    (tgt := fun e => e.1.2) fun v => by
      have hc := h.card_arrive_eq_card_depart hfr v
      have aux : ∀ g : Point2D × Point2D → Point2D,
          #{e : {e // e ∈ E.filter (Kept R)} | g e.1 = v} = #{e ∈ E | Kept R e ∧ g e = v} := fun g => by
        rw [← Finset.filter_filter]
        refine card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ => Subtype.ext) fun e he => ?_
        · exact Finset.mem_filter.mpr ⟨e.2, by simpa using he⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
          exact ⟨⟨e, h1⟩, by simpa using h2, rfl⟩
      convert hc using 1
      · convert aux Prod.snd
      · convert aux Prod.fst
  refine ⟨Ps, fun M _ f => ?_⟩
  rw [← hPs M f]
  exact (Finset.sum_coe_sort (E.filter (Kept R)) fun e => f e.1 e.2).symm

end Arrangement

/-! ## Cutting -/

/-- An interval without `u` and `v` inside that meets the interval between them lies in it. -/
theorem interval_subset {x y u v p : ℝ} (hp : min x y < p ∧ p < max x y)
    (hu : ¬(min x y < u ∧ u < max x y)) (hv : ¬(min x y < v ∧ v < max x y))
    (hpI : min u v ≤ p ∧ p ≤ max u v) :
    (min u v ≤ x ∧ x ≤ max u v) ∧ min u v ≤ y ∧ y ≤ max u v := by
  rcases le_total x y with h | h <;> rcases le_total u v with h' | h' <;>
    simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right, not_and_or, not_lt] at * <;>
    rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Two intervals that meet, neither with an end of the other inside, are the same. -/
theorem interval_eq {x y x' y' p : ℝ} (hp : min x y < p ∧ p < max x y) (hp' : min x' y' < p ∧ p < max x' y')
    (h1 : ¬(min x y < x' ∧ x' < max x y)) (h2 : ¬(min x y < y' ∧ y' < max x y))
    (h3 : ¬(min x' y' < x ∧ x < max x' y')) (h4 : ¬(min x' y' < y ∧ y < max x' y')) :
    (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) := by
  have a := interval_subset hp h1 h2 ⟨hp'.1.le, hp'.2.le⟩
  have b := interval_subset hp' h3 h4 ⟨hp.1.le, hp.2.le⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h' <;>
    simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right] at a b
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

section Cut

variable {a b : Point2D}

theorem lineMap_mem_segment (hab : a ≠ b) {r r' t : ℝ} :
    AffineMap.lineMap a b t ∈ segment ℝ (AffineMap.lineMap a b r) (AffineMap.lineMap a b r') ↔
      min r r' ≤ t ∧ t ≤ max r r' := by
  rw [← image_segment, (AffineMap.lineMap_injective ℝ hab).mem_set_image, segment_eq_uIcc]; rfl

theorem lineMap_mem_openSegment (hab : a ≠ b) {r r' t : ℝ} (hr : r ≠ r') :
    AffineMap.lineMap a b t ∈ openSegment ℝ (AffineMap.lineMap a b r) (AffineMap.lineMap a b r') ↔
      min r r' < t ∧ t < max r r' := by
  rw [← image_openSegment, (AffineMap.lineMap_injective ℝ hab).mem_set_image, openSegment_eq_Ioo' hr]; rfl

theorem exists_param {p : Point2D} (hp : p ∈ segment ℝ a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t = p := by
  rwa [segment_eq_image_lineMap] at hp

/-- Two segments that meet have a segment in common, perhaps a single point. -/
theorem exists_inter_eq_segment (a b c d : Point2D) (h : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    ∃ u v, segment ℝ a b ∩ segment ℝ c d = segment ℝ u v := by
  set f : ℝ →ᵃ[ℝ] Point2D := AffineMap.lineMap a b
  have hf : Continuous f := AffineMap.lineMap_continuous
  set K : Set ℝ := Icc 0 1 ∩ f ⁻¹' segment ℝ c d
  have hK : IsCompact K := isCompact_Icc.inter_right ((isClosed_segment c d).preimage hf)
  have hconv : Convex ℝ K := (convex_Icc 0 1).inter ((convex_segment c d).affine_preimage f)
  have him : f '' K = segment ℝ a b ∩ segment ℝ c d := by
    rw [image_inter_preimage, segment_eq_image_lineMap ℝ a b]
  have hne : K.Nonempty := by rw [← him] at h; exact h.of_image
  have hI := eq_Icc_of_connected_compact ⟨hne, hconv.isPreconnected⟩ hK
  have hle : sInf K ≤ sSup K := csInf_le_csSup hne hK.bddBelow hK.bddAbove
  exact ⟨f (sInf K), f (sSup K), by rw [← him, ← image_segment, segment_eq_Icc hle, ← hI]⟩

open Finset Classical in
/-- **Finitely many segments can be cut into pieces that meet only at their ends.** -/
theorem exists_arrangement (S : Finset (Point2D × Point2D)) : ∃ T E, Arrangement T E ∧
    (∀ p ∈ T, ∃ s ∈ S, p ∈ segment ℝ s.1 s.2) ∧
    (∀ s ∈ S, ∀ p ∈ segment ℝ s.1 s.2, p ∈ T ∨ ∃ e ∈ E, p ∈ openSegment ℝ e.1 e.2) ∧
    ∀ e ∈ E, ∃ s ∈ S, segment ℝ e.1 e.2 ⊆ segment ℝ s.1 s.2 := by
  have hc : ∀ w : (Point2D × Point2D) × Point2D × Point2D, ∃ uv : Point2D × Point2D,
      ((segment ℝ w.1.1 w.1.2 ∩ segment ℝ w.2.1 w.2.2).Nonempty →
        segment ℝ w.1.1 w.1.2 ∩ segment ℝ w.2.1 w.2.2 = segment ℝ uv.1 uv.2) ∧
      uv.1 ∈ segment ℝ w.1.1 w.1.2 ∧ uv.2 ∈ segment ℝ w.1.1 w.1.2 := fun w => by
    by_cases hw : (segment ℝ w.1.1 w.1.2 ∩ segment ℝ w.2.1 w.2.2).Nonempty
    · obtain ⟨u, v, huv⟩ := exists_inter_eq_segment _ _ _ _ hw
      exact ⟨(u, v), fun _ => huv, (huv.symm.subset (left_mem_segment ℝ u v)).1,
        (huv.symm.subset (right_mem_segment ℝ u v)).1⟩
    · exact ⟨w.1, fun hh => absurd hh hw, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  choose g hg hg1 hg2 using hc
  set T : Finset Point2D := (S.image Prod.fst ∪ S.image Prod.snd) ∪
    ((S ×ˢ S).image (fun w => (g w).1) ∪ (S ×ˢ S).image (fun w => (g w).2)) with hT
  have T1 : ∀ s ∈ S, s.1 ∈ T := fun s hs => by
    simp only [hT, Finset.mem_union]; exact Or.inl (Or.inl (mem_image_of_mem _ hs))
  have T2 : ∀ s ∈ S, s.2 ∈ T := fun s hs => by
    simp only [hT, Finset.mem_union]; exact Or.inl (Or.inr (mem_image_of_mem _ hs))
  have T3 : ∀ s ∈ S, ∀ s' ∈ S, (g (s, s')).1 ∈ T ∧ (g (s, s')).2 ∈ T := fun s hs s' hs' => by
    simp only [hT, Finset.mem_union]
    exact ⟨Or.inr (Or.inl (mem_image_of_mem (fun w => (g w).1) (mk_mem_product hs hs'))),
      Or.inr (Or.inr (mem_image_of_mem (fun w => (g w).2) (mk_mem_product hs hs')))⟩
  let E : Finset (Point2D × Point2D) := {e ∈ T ×ˢ T | e.1 ≠ e.2 ∧
    (∃ s ∈ S, segment ℝ e.1 e.2 ⊆ segment ℝ s.1 s.2) ∧ ∀ p ∈ T, p ∉ openSegment ℝ e.1 e.2}
  have memE : ∀ e, e ∈ E ↔ (e.1 ∈ T ∧ e.2 ∈ T) ∧ e.1 ≠ e.2 ∧
      (∃ s ∈ S, segment ℝ e.1 e.2 ⊆ segment ℝ s.1 s.2) ∧ ∀ p ∈ T, p ∉ openSegment ℝ e.1 e.2 :=
    fun e => by simp only [E, Finset.mem_filter, Finset.mem_product]
  refine ⟨T, E, ⟨fun e he => ((memE e).mp he).2.1, fun e he => ?_, fun e he => ((memE e).mp he).1.1,
    fun e he => ((memE e).mp he).2.2.2, ?_⟩, ?_, ?_, fun e he => ((memE e).mp he).2.2.1⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := (memE e).mp he
    refine (memE _).mpr ⟨⟨h2, h1⟩, h3.symm, ?_, ?_⟩
    · simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm ℝ e.2 e.1] using h4
    · simpa only [Prod.fst_swap, Prod.snd_swap, openSegment_symm ℝ e.2 e.1] using h5
  · rintro ⟨x, y⟩ he ⟨x', y'⟩ he' p hp hp'
    obtain ⟨⟨hx, hy⟩, hxy, ⟨s, hs, hsub⟩, hav⟩ := (memE _).mp he
    obtain ⟨⟨hx', hy'⟩, hxy', ⟨s', hs', hsub'⟩, hav'⟩ := (memE _).mp he'
    simp only at *
    have hps := hsub (openSegment_subset_segment ℝ _ _ hp)
    have hps' := hsub' (openSegment_subset_segment ℝ _ _ hp')
    have hI := hg (s, s') ⟨p, hps, hps'⟩
    obtain ⟨hu, hv⟩ := T3 s hs s' hs'
    set u := (g (s, s')).1
    set v := (g (s, s')).2
    simp only at hI
    have nd : ∀ {c d z w : Point2D}, z ≠ w → z ∈ segment ℝ c d → w ∈ segment ℝ c d → c ≠ d := by
      rintro c _ z w hzw hz hw rfl
      rw [segment_same] at hz hw; exact hzw (hz.trans hw.symm)
    -- the whole piece lies on the other segment as well
    have hin : x ∈ segment ℝ s'.1 s'.2 ∧ y ∈ segment ℝ s'.1 s'.2 := by
      have hxs := hsub (left_mem_segment ℝ x y)
      have hys := hsub (right_mem_segment ℝ x y)
      have hn := nd hxy hxs hys
      have huI : u ∈ segment ℝ s.1 s.2 := (hI.symm.subset (left_mem_segment ℝ u v)).1
      have hvI : v ∈ segment ℝ s.1 s.2 := (hI.symm.subset (right_mem_segment ℝ u v)).1
      have hpI : p ∈ segment ℝ u v := hI ▸ ⟨hps, hps'⟩
      have hau := hav u hu
      have hav := hav v hv
      suffices x ∈ segment ℝ u v ∧ y ∈ segment ℝ u v by
        rw [← hI] at this; exact ⟨this.1.2, this.2.2⟩
      obtain ⟨tx, -, rfl⟩ := exists_param hxs
      obtain ⟨ty, -, rfl⟩ := exists_param hys
      obtain ⟨tu, -, hu'⟩ := exists_param huI
      obtain ⟨tv, -, hv'⟩ := exists_param hvI
      obtain ⟨tp, -, rfl⟩ := exists_param hps
      have ht : tx ≠ ty := fun hh => hxy (by rw [hh])
      rw [← hu'] at hpI hau ⊢
      rw [← hv'] at hpI hav ⊢
      rw [lineMap_mem_openSegment hn ht] at hp hau hav
      rw [lineMap_mem_segment hn] at hpI
      rw [lineMap_mem_segment hn, lineMap_mem_segment hn]
      exact interval_subset hp hau hav hpI
    obtain ⟨hxs, hys⟩ := hin
    have hxs' := hsub' (left_mem_segment ℝ x' y')
    have hys' := hsub' (right_mem_segment ℝ x' y')
    have hn := nd hxy hxs hys
    have a1 := hav x' hx'
    have a2 := hav y' hy'
    have a3 := hav' x hx
    have a4 := hav' y hy
    obtain ⟨tx, -, rfl⟩ := exists_param hxs
    obtain ⟨ty, -, rfl⟩ := exists_param hys
    obtain ⟨tx', -, rfl⟩ := exists_param hxs'
    obtain ⟨ty', -, rfl⟩ := exists_param hys'
    obtain ⟨tp, -, rfl⟩ := exists_param hps'
    have ht : tx ≠ ty := fun hh => hxy (by rw [hh])
    have ht' : tx' ≠ ty' := fun hh => hxy' (by rw [hh])
    rw [lineMap_mem_openSegment hn ht] at hp a1 a2
    rw [lineMap_mem_openSegment hn ht'] at hp' a3 a4
    have : (tx' = tx ∧ ty' = ty) ∨ (tx' = ty ∧ ty' = tx) :=
      interval_eq hp hp' a1 a2 a3 a4
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro p hp
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hp
    rcases hp with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨s, hs, left_mem_segment ℝ _ _⟩
    · exact ⟨s, hs, right_mem_segment ℝ _ _⟩
    · exact ⟨w.1, hw.1, hg1 w⟩
    · exact ⟨w.1, hw.1, hg2 w⟩
  · intro s hs p hp
    by_cases hpT : p ∈ T
    · exact Or.inl hpT
    right
    have hn : s.1 ≠ s.2 := fun hh => by
      rw [← hh, segment_same] at hp
      exact hpT (hp ▸ T1 s hs)
    obtain ⟨t, ht, rfl⟩ := exists_param hp
    set f : ℝ →ᵃ[ℝ] Point2D := AffineMap.lineMap s.1 s.2
    have hinj : Function.Injective f := AffineMap.lineMap_injective ℝ hn
    have f0 : f 0 = s.1 := AffineMap.lineMap_apply_zero _ _
    have f1 : f 1 = s.2 := AffineMap.lineMap_apply_one _ _
    let B : Finset ℝ := {r ∈ T.preimage f hinj.injOn | r ∈ Set.Icc (0 : ℝ) 1}
    have memB : ∀ r, r ∈ B ↔ f r ∈ T ∧ r ∈ Set.Icc (0 : ℝ) 1 := fun r => by
      simp only [B, Finset.mem_filter, Finset.mem_preimage]
    have t0 : 0 < t := ht.1.lt_of_ne fun hh => hpT (by rw [← hh, f0]; exact T1 s hs)
    have t1 : t < 1 := ht.2.lt_of_ne fun hh => hpT (by rw [hh, f1]; exact T2 s hs)
    obtain ⟨r, hr, hrm⟩ := (B.filter (· < t)).exists_max_image id ⟨0, Finset.mem_filter.mpr
      ⟨(memB 0).mpr ⟨f0 ▸ T1 s hs, by simp⟩, t0⟩⟩
    obtain ⟨r', hr', hrm'⟩ := (B.filter (t < ·)).exists_min_image id ⟨1, Finset.mem_filter.mpr
      ⟨(memB 1).mpr ⟨f1 ▸ T2 s hs, by simp⟩, t1⟩⟩
    obtain ⟨hrB, hrt⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrB', hrt'⟩ := Finset.mem_filter.mp hr'
    obtain ⟨hrT, hrI⟩ := (memB r).mp hrB
    obtain ⟨hrT', hrI'⟩ := (memB r').mp hrB'
    have hrr : r < r' := hrt.trans hrt'
    have hsub : segment ℝ (f r) (f r') ⊆ segment ℝ s.1 s.2 := by
      have m : ∀ z ∈ Set.Icc (0 : ℝ) 1, f z ∈ segment ℝ s.1 s.2 := fun z hz => by
        rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hz
      exact (convex_segment s.1 s.2).segment_subset (m r hrI) (m r' hrI')
    refine ⟨(f r, f r'), (memE _).mpr ⟨⟨hrT, hrT'⟩, fun hh => hrr.ne (hinj hh), ⟨s, hs, hsub⟩,
      fun q hq hqo => ?_⟩, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := exists_param (hsub (openSegment_subset_segment ℝ _ _ hqo))
      have hz' := (lineMap_mem_openSegment hn hrr.ne).mp hqo
      rw [min_eq_left hrr.le, max_eq_right hrr.le] at hz'
      have hzB := (memB z).mpr ⟨hq, hz⟩
      rcases lt_trichotomy z t with hh | hh | hh
      · exact absurd (hrm z (Finset.mem_filter.mpr ⟨hzB, hh⟩)) (not_le.mpr hz'.1)
      · exact hpT (hh ▸ hq)
      · exact absurd (hrm' z (Finset.mem_filter.mpr ⟨hzB, hh⟩)) (not_le.mpr hz'.2)
    · refine (lineMap_mem_openSegment hn hrr.ne).mpr ?_
      rw [min_eq_left hrr.le, max_eq_right hrr.le]; exact ⟨hrt, hrt'⟩

open Finset Classical in
/-- **Whatever is drawn with finitely many segments has a boundary of rings.** Cut the segments where they
meet and keep the pieces with the inside only on the left: they can be joined into rings, each used once. -/
theorem exists_rings_of_frontier_subset (S : Finset (Point2D × Point2D)) {R : Set Point2D}
    (hR : frontier R ⊆ ⋃ s ∈ S, segment ℝ s.1 s.2) :
    ∃ T E, Arrangement T E ∧ (∀ e ∈ E, ∃ s ∈ S, segment ℝ e.1 e.2 ⊆ segment ℝ s.1 s.2) ∧
      (∀ p ∈ frontier R, p ∈ T ∨ ∃ e ∈ E, p ∈ openSegment ℝ e.1 e.2) ∧
      ∃ Ps : List RawPolygon, ∀ (M : Type*) [AddCommMonoid M] (f : Point2D → Point2D → M),
        ∑ e ∈ E with Kept R e, f e.1 e.2 =
          (Ps.map fun P => ∑ i, f (P.vertex i) (P.vertex (P.next i))).sum := by
  obtain ⟨T, E, hA, -, hcov, hsub⟩ := exists_arrangement S
  have hfr : ∀ p ∈ frontier R, p ∈ T ∨ ∃ e ∈ E, p ∈ openSegment ℝ e.1 e.2 := fun p hp => by
    obtain ⟨s, hs, hp'⟩ := mem_iUnion₂.mp (hR hp)
    exact hcov s hs p hp'
  exact ⟨T, E, hA, hsub, hfr, hA.exists_rings_kept fun p hp =>
    (hfr p hp).imp_right fun ⟨e, he, h⟩ => ⟨e, he, openSegment_subset_segment ℝ _ _ h⟩⟩

end Cut

end ComputationalGeometry
