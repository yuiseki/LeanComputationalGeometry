import LeanComputationalGeometry.Sectors

/-!
# The boundary edges of a region can be joined into rings

Let the boundary of a region lie on finitely many directed segments that meet only at their ends, each with
the inside on its left and the outside on its right. This is what an overlay has after cutting the edges
where they cross and dropping the pieces that do not stay.

* `card_arrive_eq_card_depart`: at every point as many segments arrive as depart.
* `exists_rings_of_boundary`: **so the segments can be joined into rings, using each exactly once**.

Nothing is assumed about how many segments meet at a point, nor that the region is connected. That
overlays have such segments is shown in `Arrangement.lean`.
-/

namespace ComputationalGeometry

open Point2D Set Real Filter Topology

/-! ## Directions -/

theorem polar_add_two_pi (ρ t : ℝ) : polar ρ (t + 2 * π) = polar ρ t := by
  simp [polar, cos_add_two_pi, sin_add_two_pi]

theorem continuous_polar (ρ : ℝ) : Continuous (polar ρ) := by
  have e : polar ρ = fun t => (ρ * cos t) • mk 1 0 + (ρ * sin t) • mk 0 1 := by
    funext t; apply Point2D.ext <;> simp [polar]
  rw [e]; fun_prop

/-- Every point has a direction in `[0, 2 π)`. -/
theorem exists_angle (v w : Point2D) : ∃ α ∈ Ico 0 (2 * π), w = v + polar (dist w v) α := by
  obtain ⟨t, ht⟩ := exists_polar (w - v)
  have hpi : 0 < 2 * π := by positivity
  refine ⟨toIcoMod hpi 0 t, by simpa using toIcoMod_mem_Ico hpi 0 t, ?_⟩
  have e : polar (dist w v) (toIcoMod hpi 0 t) = polar (dist w v) t := by
    rw [toIcoMod, zsmul_eq_mul]
    simp only [polar, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  rw [e, dist_eq_norm, ← dist_zero_right, ← ht]; abel

theorem orient_polar (v : Point2D) (L α ρ t : ℝ) :
    orient v (v + polar L α) (v + polar ρ t) = L * ρ * sin (t - α) := by
  simp only [orient_def, polar, x_add, y_add, x_mk, y_mk, sin_sub]; ring

theorem mem_openSegment_polar {v : Point2D} {L α ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < L) :
    v + polar ρ α ∈ openSegment ℝ v (v + polar L α) := by
  have hL : 0 < L := h0.trans h1
  refine ⟨1 - ρ / L, ρ / L, by rw [sub_pos, div_lt_one hL]; exact h1, by positivity, by ring, ?_⟩
  apply Point2D.ext <;> simp only [polar, x_add, y_add, x_smul, y_smul, x_mk, y_mk] <;> field_simp <;> ring

theorem mem_segment_polar {v p : Point2D} {L α : ℝ} (hL : 0 ≤ L) (hp : p ∈ segment ℝ v (v + polar L α)) :
    p = v + polar (dist p v) α := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  obtain rfl : s = 1 - t := by linarith
  have e : (1 - t) • v + t • (v + polar L α) = v + polar (t * L) α := by
    apply Point2D.ext <;> simp only [polar, x_add, y_add, x_smul, y_smul, x_mk, y_mk] <;> ring
  rw [e, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right, dist_polar_zero (mul_nonneg ht hL)]

/-- The next direction is that of the next ray, up to a full turn. -/
theorem nextAngle_eq {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    nextAngle θ i = θ (finRotate n i) ∨ nextAngle θ i = θ (finRotate n i) + 2 * π := by
  unfold nextAngle
  split_ifs with h
  · left; congr 1; apply Fin.ext
    rw [val_finRotate, Nat.mod_eq_of_lt h]
  · right; congr 2; apply Fin.ext
    rw [val_finRotate, show (i : ℕ) + 1 = n by have := i.isLt; omega, Nat.mod_self]

section Rays

variable {n : ℕ} {θ : Fin n → ℝ} (hθ : StrictMono θ) (hturn : ∀ i j, θ i < θ j + 2 * π)
include hθ hturn

theorem lt_nextAngle (i : Fin n) : θ i < nextAngle θ i := by
  unfold nextAngle; split_ifs with hj
  · exact hθ (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · exact hturn _ _

/-- Turning a little to the left from a ray leads into the sector after it. -/
theorem eventually_mem_sector_after (v : Point2D) {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < ε) (k : Fin n) :
    ∀ᶠ t in 𝓝[>] (θ k), v + polar ρ t ∈ sector θ v ε k := by
  filter_upwards [Ioo_mem_nhdsGT (lt_nextAngle hθ hturn k)] with t ht
  exact ⟨(ρ, t), ⟨⟨h0, h1⟩, ht⟩, rfl⟩

/-- Turning a little to the right leads into the sector before it. -/
theorem eventually_mem_sector_before (v : Point2D) {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < ε) (i : Fin n) :
    ∀ᶠ t in 𝓝[<] (θ (finRotate n i)), v + polar ρ t ∈ sector θ v ε i := by
  have hlt := lt_nextAngle hθ hturn i
  rcases nextAngle_eq θ i with h | h
  · filter_upwards [Ioo_mem_nhdsLT (h ▸ hlt)] with t ht
    exact ⟨(ρ, t), ⟨⟨h0, h1⟩, ht.1, by simpa [h] using ht.2⟩, rfl⟩
  · have h2 : θ i - 2 * π < θ (finRotate n i) := by linarith
    filter_upwards [Ioo_mem_nhdsLT h2] with t ht
    exact ⟨(ρ, t + 2 * π), ⟨⟨h0, h1⟩, by simp only; linarith [ht.1], by
      simp only; rw [h]; linarith [ht.2]⟩, by simp only [polar_add_two_pi]⟩

end Rays

/-! ## Segments around a point -/

section Boundary

variable {E : Type*} [Fintype E] {src tgt : E → Point2D} {R : Set Point2D}
  (hne : ∀ e, src e ≠ tgt e)
  (hdis : ∀ e e', e ≠ e' → Disjoint (openSegment ℝ (src e) (tgt e)) (openSegment ℝ (src e') (tgt e')))
  (hend : ∀ e e', src e ∉ openSegment ℝ (src e') (tgt e') ∧ tgt e ∉ openSegment ℝ (src e') (tgt e'))
  (hfr : ∀ p ∈ frontier R, ∃ e, p ∈ segment ℝ (src e) (tgt e))
  (hside : ∀ e, ∀ p ∈ openSegment ℝ (src e) (tgt e), ∀ᶠ q in 𝓝 p,
    (0 < orient (src e) (tgt e) q → q ∈ R) ∧ (orient (src e) (tgt e) q < 0 → q ∉ R))
include hne hdis hend hfr hside

open Finset Classical in
/-- **At every point as many boundary segments arrive as depart.** -/
theorem card_arrive_eq_card_depart (v : Point2D) : #{e | tgt e = v} = #{e | src e = v} := by
  set I : Finset E := {e | src e = v ∨ tgt e = v} with hI
  have memI : ∀ e, e ∈ I ↔ src e = v ∨ tgt e = v := fun e => by simp [hI]
  rcases I.eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
  · have h1 : ∀ e, ¬(src e = v ∨ tgt e = v) := fun e h => by
      have := (memI e).mpr h; rw [h0] at this; simp at this
    rw [filter_false_of_mem fun e _ h => h1 e (Or.inr h), filter_false_of_mem fun e _ h => h1 e (Or.inl h)]
  -- the point is an end, so it is on no other segment
  have hv : ∀ e, v ∉ openSegment ℝ (src e) (tgt e) := fun e => by
    rcases (memI e₀).mp he₀ with h | h
    · exact h ▸ (hend e₀ e).1
    · exact h ▸ (hend e₀ e).2
  -- the other end, its direction and distance
  let far : E → Point2D := fun e => if src e = v then tgt e else src e
  have hfar : ∀ e ∈ I, (src e = v ∧ far e = tgt e) ∨ (src e ≠ v ∧ tgt e = v ∧ far e = src e) :=
    fun e he => by
      by_cases h : src e = v
      · exact Or.inl ⟨h, by simp [far, h]⟩
      · exact Or.inr ⟨h, ((memI e).mp he).resolve_left h, by simp [far, h]⟩
  choose α hα hpol using fun e => exists_angle v (far e)
  set L : E → ℝ := fun e => dist (far e) v
  have hL : ∀ e ∈ I, 0 < L e := fun e he => by
    refine dist_pos.mpr ?_
    rcases hfar e he with ⟨h, h'⟩ | ⟨h, -, h'⟩
    · rw [h', ← h]; exact (hne e).symm
    · rwa [h']
  have hseg : ∀ e ∈ I, segment ℝ (src e) (tgt e) = segment ℝ v (v + polar (L e) (α e)) ∧
      openSegment ℝ (src e) (tgt e) = openSegment ℝ v (v + polar (L e) (α e)) := fun e he => by
    rw [← hpol]
    rcases hfar e he with ⟨h, h'⟩ | ⟨-, h, h'⟩
    · rw [h', h]; exact ⟨rfl, rfl⟩
    · rw [h', h]; exact ⟨segment_symm _ _ _, openSegment_symm _ _ _⟩
  have hinj : ∀ e ∈ I, ∀ e' ∈ I, α e = α e' → e = e' := fun e he e' he' h => by
    by_contra hn
    have hm : 0 < min (L e) (L e') := lt_min (hL e he) (hL e' he')
    refine Set.not_disjoint_iff.mpr ⟨v + polar (min (L e) (L e') / 2) (α e), ?_, ?_⟩ (hdis e e' hn)
    · rw [(hseg e he).2]
      exact mem_openSegment_polar (by positivity) (by linarith [min_le_left (L e) (L e')])
    · rw [(hseg e' he').2, h]
      exact mem_openSegment_polar (by positivity) (by linarith [min_le_right (L e) (L e')])
  -- the rays in order
  set A := I.image α
  let θ : Fin #A → ℝ := A.orderEmbOfFin rfl
  have hθ : StrictMono θ := (A.orderEmbOfFin rfl).strictMono
  have hθI : ∀ k, ∃ e ∈ I, α e = θ k := fun k => mem_image.mp (A.orderEmbOfFin_mem rfl k)
  have hIθ : ∀ e ∈ I, ∃ k, θ k = α e := fun e he => by
    have : α e ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem α he
    exact this
  have hturn : ∀ i j, θ i < θ j + 2 * π := fun i j => by
    obtain ⟨e, -, h⟩ := hθI i
    obtain ⟨e', -, h'⟩ := hθI j
    rw [← h, ← h']; linarith [(hα e).2, (hα e').1]
  -- a small distance
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ e, (e ∈ I → ε ≤ L e) ∧
      (e ∉ I → ∀ p ∈ segment ℝ (src e) (tgt e), ε ≤ dist p v)) ∧ 0 < ε := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ((eventually_all.mpr fun e => ?_).and
      self_mem_nhdsWithin)
    by_cases he : e ∈ I
    · filter_upwards [Ioo_mem_nhdsGT (hL e he)] with x hx
      exact ⟨fun _ => hx.2.le, fun h => absurd he h⟩
    · have hvs : v ∉ segment ℝ (src e) (tgt e) := fun h => by
        have hn := (not_or.mp (mt (memI e).mpr he))
        exact hv e (mem_openSegment_of_ne_left_right hn.1 hn.2 h)
      have hpos := ((isClosed_segment (src e) (tgt e)).notMem_iff_infDist_pos
        ⟨_, left_mem_segment ℝ _ _⟩).mp hvs
      filter_upwards [Ioo_mem_nhdsGT hpos] with x hx
      exact ⟨fun h => absurd h he, fun _ p hp => hx.2.le.trans
        (by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hp)⟩
  have hR : ∀ p ∈ frontier R, p ≠ v → dist p v < ε → ∃ k, p ∈ rayPiece θ v ε k := fun p hp hpv hd => by
    obtain ⟨e, he⟩ := hfr p hp
    have heI : e ∈ I := by
      by_contra h; exact absurd ((hε e).2 h p he) (not_le.mpr hd)
    obtain ⟨k, hk⟩ := hIθ e heI
    rw [(hseg e heI).1] at he
    exact ⟨k, dist p v, ⟨dist_pos.mpr hpv, hd⟩, by
      simp only; rw [hk]; exact (mem_segment_polar (hL e heI).le he).symm⟩
  -- what the segment on the ray after sector `i` says about the two sectors
  have key : ∀ i, ∀ e ∈ I, α e = θ (finRotate _ i) →
      (src e = v → Disjoint (sector θ v ε i) R ∧ sector θ v ε (finRotate _ i) ⊆ R) ∧
      (tgt e = v → sector θ v ε i ⊆ R ∧ Disjoint (sector θ v ε (finRotate _ i)) R) := fun i e he hk => by
    have hr0 : 0 < ε / 2 := by positivity
    have hr1 : ε / 2 < ε := by linarith
    have hrL : ε / 2 < L e := hr1.trans_le ((hε e).1 he)
    have hp : v + polar (ε / 2) (α e) ∈ openSegment ℝ (src e) (tgt e) := by
      rw [(hseg e he).2]; exact mem_openSegment_polar hr0 hrL
    have hc : Tendsto (fun t => v + polar (ε / 2) t) (𝓝 (α e)) (𝓝 (v + polar (ε / 2) (α e))) :=
      (continuous_const.add (continuous_polar _)).tendsto _
    have hs := hc.eventually (hside e _ hp)
    have hpi := pi_pos
    have hLp : 0 < L e * (ε / 2) := mul_pos (hL e he) hr0
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (((hs.filter_mono nhdsWithin_le_nhds).and
      (hk ▸ eventually_mem_sector_after hθ hturn v hr0 hr1 (finRotate _ i))).and
      (Ioo_mem_nhdsGT (show α e < α e + π by linarith))).exists
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (((hs.filter_mono nhdsWithin_le_nhds).and
      (hk ▸ eventually_mem_sector_before hθ hturn v hr0 hr1 i)).and
      (Ioo_mem_nhdsLT (show α e - π < α e by linarith))).exists
    have ot : 0 < orient v (far e) (v + polar (ε / 2) t) := by
      rw [hpol e, orient_polar]
      exact mul_pos hLp (sin_pos_of_pos_of_lt_pi (by linarith [ht3.1]) (by linarith [ht3.2]))
    have ou : orient v (far e) (v + polar (ε / 2) u) < 0 := by
      rw [hpol e, orient_polar]
      exact mul_neg_of_pos_of_neg hLp (sin_neg_of_neg_of_neg_pi_lt (by linarith [hu3.2])
        (by linarith [hu3.1]))
    have full : ∀ j q, q ∈ sector θ v ε j → q ∈ R → sector θ v ε j ⊆ R := fun j q hq hqR =>
      (sector_subset_or_disjoint hθ hturn hR j).resolve_right fun h => Set.disjoint_left.mp h hq hqR
    have empty : ∀ j q, q ∈ sector θ v ε j → q ∉ R → Disjoint (sector θ v ε j) R := fun j q hq hqR =>
      (sector_subset_or_disjoint hθ hturn hR j).resolve_left fun h => hqR (h hq)
    rcases hfar e he with ⟨h, h'⟩ | ⟨hn, h, h'⟩
    · rw [h, ← h'] at ht1 hu1
      refine ⟨fun _ => ⟨empty _ _ hu2 (hu1.2 ou), full _ _ ht2 (ht1.1 ot)⟩, fun h2 => ?_⟩
      exact absurd (h.trans h2.symm) (hne e)
    · rw [h, ← h', orient_swap₁₂] at ht1 hu1
      exact ⟨fun h2 => absurd h2 hn, fun _ => ⟨full _ _ hu2 (hu1.1 (by linarith)),
        empty _ _ ht2 (ht1.2 (by linarith))⟩⟩
  have hnon := fun i => sector_nonempty (v := v) hθ hturn hε0 i
  have hidx : ∀ e ∈ I, ∃ i, α e = θ (finRotate _ i) := fun e he => by
    obtain ⟨k, hk⟩ := hIθ e he
    exact ⟨(finRotate _).symm k, by rw [Equiv.apply_symm_apply, hk]⟩
  have : Nonempty (Fin #A) := ⟨(hIθ e₀ he₀).choose⟩
  choose! idx hidx using hidx
  have hcount := card_depart_eq_card_arrive hθ hturn hR hε0
  have c1 : #{e | src e = v} = #{i | Disjoint (sector θ v ε i) R ∧ sector θ v ε (finRotate _ i) ⊆ R} := by
    refine card_bij (fun e _ => idx e) (fun e he => ?_) (fun e he e' he' h => ?_) fun i hi => ?_
    · have h : src e = v := by simpa using he
      have hm := (memI e).mpr (Or.inl h)
      simpa using (key _ e hm (hidx e hm)).1 h
    · have hm := (memI e).mpr (Or.inl (by simpa using he))
      have hm' := (memI e').mpr (Or.inl (by simpa using he'))
      exact hinj e hm e' hm' (by rw [hidx e hm, hidx e' hm', h])
    · obtain ⟨e, he, hk⟩ := hθI (finRotate _ i)
      have hi' : Disjoint (sector θ v ε i) R ∧ sector θ v ε (finRotate _ i) ⊆ R := by simpa using hi
      have hs : src e = v := ((memI e).mp he).resolve_right fun h => by
        obtain ⟨x, hx⟩ := hnon i
        exact Set.disjoint_left.mp hi'.1 hx (((key i e he hk).2 h).1 hx)
      exact ⟨e, by simpa using hs, (finRotate _).injective (hθ.injective ((hidx e he).symm.trans hk))⟩
  have c2 : #{e | tgt e = v} = #{i | sector θ v ε i ⊆ R ∧ Disjoint (sector θ v ε (finRotate _ i)) R} := by
    refine card_bij (fun e _ => idx e) (fun e he => ?_) (fun e he e' he' h => ?_) fun i hi => ?_
    · have h : tgt e = v := by simpa using he
      have hm := (memI e).mpr (Or.inr h)
      simpa using (key _ e hm (hidx e hm)).2 h
    · have hm := (memI e).mpr (Or.inr (by simpa using he))
      have hm' := (memI e').mpr (Or.inr (by simpa using he'))
      exact hinj e hm e' hm' (by rw [hidx e hm, hidx e' hm', h])
    · obtain ⟨e, he, hk⟩ := hθI (finRotate _ i)
      have hi' : sector θ v ε i ⊆ R ∧ Disjoint (sector θ v ε (finRotate _ i)) R := by simpa using hi
      have hs : tgt e = v := ((memI e).mp he).resolve_left fun h => by
        obtain ⟨x, hx⟩ := hnon i
        exact Set.disjoint_left.mp ((key i e he hk).1 h).1 hx (hi'.1 hx)
      exact ⟨e, by simpa using hs, (finRotate _).injective (hθ.injective ((hidx e he).symm.trans hk))⟩
  rw [c1, c2]; exact hcount.symm

/-- **The boundary segments of a region can be joined into rings, using each exactly once.** -/
theorem exists_rings_of_boundary : ∃ Ps : List RawPolygon,
    ∀ (M : Type*) [AddCommMonoid M] (f : Point2D → Point2D → M),
      ∑ e, f (src e) (tgt e) = (Ps.map fun P => ∑ i, f (P.vertex i) (P.vertex (P.next i))).sum := by
  classical
  exact exists_rings fun v => by
    convert card_arrive_eq_card_depart hne hdis hend hfr hside v

end Boundary

end ComputationalGeometry
