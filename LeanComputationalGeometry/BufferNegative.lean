import LeanComputationalGeometry.OverlayShared

/-!
# Buffers with a negative distance

`erode r S` is what is left of `S` when everything nearer than `r` to its outside is taken away: the points
whose disk of radius `r` lies in `S`.

* `buffer_subset_iff`: growing `S` stays within `T` exactly when `S` lies in the shrunken `T`.
* `buffer_erode_subset`, `subset_erode_buffer`: **shrinking and growing again gives at most the region back,
  growing and shrinking again at least**. In general neither gives it back: see
  `Examples/BufferNegative.lean`.
* `erode_erode`, `erode_inter`: two steps in a row are one by the sum of the distances; the intersection can
  be shrunk part by part (the union cannot).
* `RawPolygon.IsSimple.frontier_region`: the boundary of a simple polygon in the sense of topology is its
  ring.
* `RawPolygon.IsSimple.mem_erode_region`: **a point is in the shrunken polygon when it is in the polygon and
  at least `r` away from every edge.**
-/

namespace ComputationalGeometry

open Point2D Set Filter Topology

/-- The points whose closed disk of radius `r` lies in `S`. -/
def erode (r : ℝ) (S : Set Point2D) : Set Point2D := {p | ∀ q, dist p q ≤ r → q ∈ S}

/-- Shrinking is growing the outside. -/
theorem erode_eq_compl_buffer (r : ℝ) (S : Set Point2D) : erode r S = (buffer r Sᶜ)ᶜ := by
  ext p
  simp only [erode, buffer, mem_ofPred_eq, mem_compl_iff, not_exists, not_and]
  exact forall_congr' fun q => ⟨fun h hq hd => hq (h hd), fun h hd => by_contra fun hq => h hq hd⟩

theorem erode_subset {r : ℝ} (hr : 0 ≤ r) (S : Set Point2D) : erode r S ⊆ S :=
  fun p hp => hp p (by simpa using hr)

theorem erode_mono {r s : ℝ} {S T : Set Point2D} (hrs : r ≤ s) (h : S ⊆ T) : erode s S ⊆ erode r T :=
  fun _ hp q hd => h (hp q (hd.trans hrs))

/-- **Growing `S` stays within `T` exactly when `S` lies in the shrunken `T`.** -/
theorem buffer_subset_iff (r : ℝ) (S T : Set Point2D) : buffer r S ⊆ T ↔ S ⊆ erode r T :=
  ⟨fun h q hq p hd => h ⟨q, hq, by rwa [dist_comm]⟩,
    fun h p ⟨q, hq, hd⟩ => h hq p (by rwa [dist_comm])⟩

/-- **Shrinking and growing again gives at most the region back.** -/
theorem buffer_erode_subset (r : ℝ) (S : Set Point2D) : buffer r (erode r S) ⊆ S :=
  (buffer_subset_iff r _ S).mpr Subset.rfl

/-- **Growing and shrinking again gives at least the region back.** -/
theorem subset_erode_buffer (r : ℝ) (S : Set Point2D) : S ⊆ erode r (buffer r S) :=
  (buffer_subset_iff r S _).mp Subset.rfl

/-- **Two steps in a row are one by the sum of the distances.** -/
theorem erode_erode {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (S : Set Point2D) :
    erode r (erode s S) = erode (r + s) S := by
  rw [erode_eq_compl_buffer, erode_eq_compl_buffer s, compl_compl, buffer_buffer hr hs,
    ← erode_eq_compl_buffer]

/-- **An intersection can be shrunk part by part.** -/
theorem erode_inter (r : ℝ) (S T : Set Point2D) : erode r (S ∩ T) = erode r S ∩ erode r T := by
  ext p; exact ⟨fun h => ⟨fun q hd => (h q hd).1, fun q hd => (h q hd).2⟩, fun h q hd => ⟨h.1 q hd, h.2 q hd⟩⟩

/-- A point of a closed set stays when the boundary is at least `r` away, and only then. -/
theorem mem_erode_iff_frontier {r : ℝ} (hr : 0 < r) {S : Set Point2D} (hS : IsClosed S) (p : Point2D) :
    p ∈ erode r S ↔ p ∈ S ∧ ∀ q ∈ frontier S, r ≤ dist p q := by
  constructor
  · refine fun h => ⟨erode_subset hr.le S h, fun q hq => ?_⟩
    by_contra hd
    rw [not_le] at hd
    refine hq.2 (mem_interior.mpr ⟨Metric.ball p r, fun x hx => h x ?_, Metric.isOpen_ball, ?_⟩)
    · rw [dist_comm]; exact (Metric.mem_ball.mp hx).le
    · rwa [Metric.mem_ball, dist_comm]
  · rintro ⟨hp, h⟩ q hd
    have hball : Metric.ball p r ⊆ S := by
      refine (subset_or_disjoint_of_frontier (convex_ball p r).isPreconnected
        (disjoint_left.mpr fun x hx hf => ?_)).resolve_right
          fun hdis => disjoint_left.mp hdis (Metric.mem_ball_self hr) hp
      have := h x hf
      rw [Metric.mem_ball, dist_comm] at hx
      linarith
    have hc := hS.closure_subset_iff.mpr hball
    rw [closure_ball p hr.ne'] at hc
    exact hc (by rwa [Metric.mem_closedBall, dist_comm])

namespace RawPolygon

variable {P : RawPolygon}

theorem IsSimple.onBoundary_subset_frontier_of_isCCW (hP : P.IsSimple) (hccw : P.IsCCW) :
    {p | P.OnBoundary p} ⊆ frontier P.region := by
  rintro p ⟨i, hi⟩
  have hvv : P.vertex i ≠ P.vertex (P.next i) := hP.edge_nondegenerate i
  have h1 : openSegment ℝ (P.vertex i) (P.vertex (P.next i)) ⊆ frontier P.region := fun q hq =>
    (inter_self P.region ▸ (halfPlanes_same hvv (orient_eq_zero_of_mem_openSegment hq)
      (hP.eventually_mem_region_iff hccw i hq) (hP.eventually_mem_region_iff hccw i hq)).1)
  have h2 := isClosed_frontier.closure_subset_iff.mpr h1
  rw [closure_openSegment] at h2
  exact h2 hi

/-- **The boundary of a simple polygon is its ring.** -/
theorem IsSimple.frontier_region (hP : P.IsSimple) : frontier P.region = {p | P.OnBoundary p} := by
  refine Subset.antisymm P.frontier_region_subset ?_
  rcases lt_trichotomy P.signedArea2 0 with h | h | h
  · have := hP.reverse.onBoundary_subset_frontier_of_isCCW ((isCCW_reverse_iff P).mpr h)
    rw [region_reverse] at this
    exact fun p hp => this ((onBoundary_reverse P p).mpr hp)
  · exact absurd h hP.signedArea2_ne_zero
  · exact hP.onBoundary_subset_frontier_of_isCCW h

/-- **A point is in the shrunken polygon when it is in the polygon and at least `r` away from every
edge.** -/
theorem IsSimple.mem_erode_region (hP : P.IsSimple) {r : ℝ} (hr : 0 < r) (p : Point2D) :
    p ∈ erode r P.region ↔
      p ∈ P.region ∧ ∀ i, r ^ 2 ≤ segSqDist (P.vertex i) (P.vertex (P.next i)) p := by
  rw [mem_erode_iff_frontier hr P.isClosed_region, hP.frontier_region]
  refine and_congr_right fun _ => ⟨fun h i => ?_, ?_⟩
  · rw [segSqDist, ← dist_sq_eq_sqDist]
    exact pow_le_pow_left₀ hr.le (h _ ⟨i, closestOnSeg_mem _ _ p⟩) 2
  · rintro h q ⟨i, hi⟩
    have h1 := (h i).trans (segSqDist_le _ _ p hi)
    rw [← dist_sq_eq_sqDist] at h1
    exact (pow_le_pow_iff_left₀ hr.le dist_nonneg two_ne_zero).mp h1

end RawPolygon

end ComputationalGeometry
