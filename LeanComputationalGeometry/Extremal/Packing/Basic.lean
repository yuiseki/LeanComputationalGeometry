import LeanComputationalGeometry.Extremal.Configuration
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Finite equal-radius ball packings

`IsBallPacking` separates containment of closed balls from disjointness of
their open interiors. This lets tangent balls count as a packing.
-/

namespace ComputationalGeometry

open Set Metric

variable {α : Type*}

/-- A finite packing of equal-radius balls contained in a region.
Closed balls are contained in `K`; their open interiors are pairwise disjoint.
-/
def IsBallPacking [PseudoMetricSpace α] {n : ℕ} (K : Set α) (r : ℝ) (x : Fin n → α) : Prop :=
  0 ≤ r ∧ (∀ i, closedBall (x i) r ⊆ K) ∧
    ∀ i j, i ≠ j → Disjoint (ball (x i) r) (ball (x j) r)

/-- The set of centers whose closed `r`-ball lies in `K`. -/
def erodedRegion [PseudoMetricSpace α] (K : Set α) (r : ℝ) : Set α :=
  {x | closedBall x r ⊆ K}

theorem mem_erodedRegion [PseudoMetricSpace α] {K : Set α} {r : ℝ} {x : α} :
    x ∈ erodedRegion K r ↔ closedBall x r ⊆ K := Iff.rfl

theorem erodedRegion_mono [PseudoMetricSpace α] {K L : Set α} {r : ℝ} (h : K ⊆ L) :
    erodedRegion K r ⊆ erodedRegion L r := fun _ hx _ hz => h (hx hz)

theorem erodedRegion_antitone_radius [PseudoMetricSpace α] {K : Set α} {r s : ℝ} (hrs : r ≤ s) :
    erodedRegion K s ⊆ erodedRegion K r := by
  intro x hx z hz
  exact hx (closedBall_subset_closedBall hrs hz)

theorem erodedRegion_subset [PseudoMetricSpace α] {K : Set α} {r : ℝ} (hr : 0 ≤ r) :
    erodedRegion K r ⊆ K := by
  intro x hx
  exact hx (by simp [mem_closedBall, dist_self, hr])

theorem IsBallPacking.centers_in_erodedRegion [PseudoMetricSpace α] {n : ℕ} {K : Set α} {r : ℝ}
    {x : Fin n → α} (h : IsBallPacking K r x) :
    ∀ i, x i ∈ erodedRegion K r := h.2.1

theorem isBallPacking_of_isSep [PseudoMetricSpace α] {n : ℕ} {K : Set α} {r : ℝ}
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

/-- In a real normed space, disjoint open interiors are equivalent to center
separation. The zero-radius case is handled separately because the open balls
are empty there and the positive-radius metric theorem does not apply.
-/
theorem isBallPacking_iff_isSep [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ} {K : Set α} {r : ℝ}
    {x : Fin n → α} :
    IsBallPacking K r x ↔ 0 ≤ r ∧ IsSep (erodedRegion K r) (2 * r) x := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun i j hij => ?_⟩
    by_cases hr : r = 0
    · simp [hr]
    · have hrpos : 0 < r := lt_of_le_of_ne h.1 (Ne.symm hr)
      have := (disjoint_ball_ball_iff hrpos hrpos).mp (h.2.2 i j hij)
      nlinarith
  · rintro ⟨hr, h⟩
    exact isBallPacking_of_isSep hr h

theorem IsBallPacking.mono_set [PseudoMetricSpace α] {n : ℕ} {K L : Set α}
    {r : ℝ} {x : Fin n → α} (h : IsBallPacking K r x) (hKL : K ⊆ L) :
    IsBallPacking L r x :=
  ⟨h.1, fun i _z hz => hKL (h.2.1 i hz), h.2.2⟩

theorem IsBallPacking.comp_embedding [PseudoMetricSpace α] {n m : ℕ} {K : Set α}
    {r : ℝ} {x : Fin n → α} (h : IsBallPacking K r x) (e : Fin m ↪ Fin n) :
    IsBallPacking K r (x ∘ e) := by
  refine ⟨h.1, fun i z hz => h.2.1 (e i) hz, fun i j hij => ?_⟩
  exact h.2.2 (e i) (e j) (fun heq => hij (e.injective heq))

theorem IsBallPacking.comp_perm [PseudoMetricSpace α] {n : ℕ} {K : Set α}
    {r : ℝ} (x : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    IsBallPacking K r (x ∘ τ) ↔ IsBallPacking K r x := by
  constructor
  · intro h
    have h' := h.comp_embedding τ.symm.toEmbedding
    simpa [Function.comp_assoc] using h'
  · intro h
    exact h.comp_embedding τ.toEmbedding

theorem IsBallPacking.mono_radius [PseudoMetricSpace α] {n : ℕ} {K : Set α}
    {r s : ℝ} {x : Fin n → α} (h : IsBallPacking K r x) (hs : 0 ≤ s)
    (hsr : s ≤ r) : IsBallPacking K s x := by
  refine ⟨hs, fun i => (closedBall_subset_closedBall hsr).trans (h.2.1 i), ?_⟩
  intro i j hij
  exact (h.2.2 i j hij).mono (ball_subset_ball hsr) (ball_subset_ball hsr)

theorem IsBallPacking.injective [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ} {K : Set α} {r : ℝ} {x : Fin n → α}
    (h : IsBallPacking K r x) (hr : 0 < r) : Function.Injective x := by
  exact IsSep.injective (isBallPacking_iff_isSep.mp h).2 (by positivity)

theorem erodedRegion_isometryEquiv [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) (K : Set α) (r : ℝ) :
    e '' erodedRegion K r = erodedRegion (e '' K) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    have heq : dist (e.symm z) x = dist z (e x) := by
      rw [← e.dist_eq (e.symm z) x]
      simp
    have hmem : e.symm z ∈ closedBall x r := by
      change dist (e.symm z) x ≤ r
      rw [heq]
      exact hz
    exact hx hmem
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    intro z hz
    have hz' : dist (e z) y ≤ r := by
      change dist z (e.symm y) ≤ r at hz
      calc
        dist (e z) y = dist (e z) (e (e.symm y)) := by rw [e.apply_symm_apply]
        _ = dist z (e.symm y) := e.dist_eq z (e.symm y)
        _ ≤ r := hz
    obtain ⟨w, hw, hwy⟩ := hy hz'
    have hwz : w = z := e.injective hwy
    simpa [hwz] using hw

theorem erodedRegion_eq_iInter_add [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) (r : ℝ) :
    erodedRegion K r = ⋂ v : closedBall (0 : α) r, {x | x + v.1 ∈ K} := by
  ext x
  simp only [erodedRegion, mem_ofPred_eq, mem_iInter]
  constructor
  · intro hx v
    have hv : x + v.1 ∈ closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa using (Metric.mem_closedBall.mp v.2)
    exact hx hv
  · intro hx y hy
    let v : α := y - x
    have hnorm : ‖y - x‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hv : v ∈ closedBall (0 : α) r := by
      change dist v 0 ≤ r
      simpa [v, dist_eq_norm] using hnorm
    have := hx ⟨v, hv⟩
    simpa [v] using this

theorem isClosed_erodedRegion [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} (hK : IsClosed K) (r : ℝ) : IsClosed (erodedRegion K r) := by
  rw [erodedRegion_eq_iInter_add]
  exact isClosed_iInter fun v => hK.preimage (continuous_id.add continuous_const)

theorem isCompact_erodedRegion [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (erodedRegion K r) := by
  apply hK.of_isClosed_subset (isClosed_erodedRegion hK.isClosed r)
  exact erodedRegion_subset hr

end ComputationalGeometry
