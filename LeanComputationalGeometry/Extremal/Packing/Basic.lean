import LeanComputationalGeometry.Extremal.Configuration

/-! # Finite equal-radius ball packings

`IsBallPacking` separates containment of closed balls from disjointness of
their open interiors. This lets tangent balls count as a packing.
-/

namespace ComputationalGeometry

open Set Metric

variable {α : Type*} [PseudoMetricSpace α]

/-- A finite packing of equal-radius balls contained in a region.
Closed balls are contained in `K`; their open interiors are pairwise disjoint.
-/
def IsBallPacking {n : ℕ} (K : Set α) (r : ℝ) (x : Fin n → α) : Prop :=
  0 ≤ r ∧ (∀ i, closedBall (x i) r ⊆ K) ∧
    ∀ i j, i ≠ j → Disjoint (ball (x i) r) (ball (x j) r)

/-- The set of centers whose closed `r`-ball lies in `K`. -/
def erodedRegion (K : Set α) (r : ℝ) : Set α :=
  {x | closedBall x r ⊆ K}

theorem mem_erodedRegion {K : Set α} {r : ℝ} {x : α} :
    x ∈ erodedRegion K r ↔ closedBall x r ⊆ K := Iff.rfl

theorem erodedRegion_mono {K L : Set α} {r : ℝ} (h : K ⊆ L) :
    erodedRegion K r ⊆ erodedRegion L r := fun _ hx _ hz => h (hx hz)

theorem erodedRegion_antitone_radius {K : Set α} {r s : ℝ} (hrs : r ≤ s) :
    erodedRegion K s ⊆ erodedRegion K r := by
  intro x hx z hz
  exact hx (closedBall_subset_closedBall hrs hz)

theorem erodedRegion_subset {K : Set α} {r : ℝ} (hr : 0 ≤ r) :
    erodedRegion K r ⊆ K := by
  intro x hx
  exact hx (by simp [mem_closedBall, dist_self, hr])

theorem IsBallPacking.centers_in_erodedRegion {n : ℕ} {K : Set α} {r : ℝ}
    {x : Fin n → α} (h : IsBallPacking K r x) :
    ∀ i, x i ∈ erodedRegion K r := h.2.1

theorem isBallPacking_of_isSep {n : ℕ} {K : Set α} {r : ℝ}
    {x : Fin n → α} (hr : 0 ≤ r) (h : IsSep (erodedRegion K r) (2 * r) x) :
    IsBallPacking K r x := by
  refine ⟨hr, h.1, fun i j hij => ?_⟩
  rw [Set.disjoint_left]
  intro z hzi hzj
  have h1 : dist (x i) z < r := by simpa [dist_comm] using mem_ball.mp hzi
  have h2 : dist z (x j) < r := mem_ball.mp hzj
  have hdist := h.2 i j hij
  have htri := dist_triangle (x i) z (x j)
  linarith

end ComputationalGeometry
