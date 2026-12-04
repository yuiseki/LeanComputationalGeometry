import LeanComputationalGeometry.Point
import LeanComputationalGeometry.Extremal.Packing.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Lebesgue area of planar disks -/

namespace ComputationalGeometry

open MeasureTheory
open scoped ENNReal

/-- Open disks in the computational plane are Lebesgue measurable. -/
theorem measurableSet_planarBall (x : Point2D) (r : ℝ) :
    MeasurableSet (Metric.ball x r) := measurableSet_ball

/-- Closed disks in the computational plane are Lebesgue measurable. -/
theorem measurableSet_planarClosedBall (x : Point2D) (r : ℝ) :
    MeasurableSet (Metric.closedBall x r) := measurableSet_closedBall

/-- Mathlib's two-dimensional Euclidean ball formula, stated for `Point2D`. -/
theorem volume_planarBall (x : Point2D) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi :=
  EuclideanSpace.volume_ball_fin_two x r

/-- The closed-disk area agrees with its open-disk area. -/
theorem volume_planarClosedBall (x : Point2D) (r : ℝ) :
    volume (Metric.closedBall x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi :=
  EuclideanSpace.volume_closedBall_fin_two x r

/-- The boundary circle has planar Lebesgue measure zero. -/
theorem volume_planarSphere (x : Point2D) (r : ℝ) :
    volume (Metric.sphere x r) = 0 := by
  rw [← Metric.closedBall_sdiff_ball, measure_sdiff Metric.ball_subset_closedBall
    (measurableSet_planarBall x r).nullMeasurableSet]
  · rw [volume_planarClosedBall, volume_planarBall]
    simp
  · rw [volume_planarBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top

/-- The convex hull of finitely many points in a disk is contained in that
disk, so its planar area is at most the disk area. This is the area component
of the Oler specialization to circular containers. -/
theorem convexHull_volume_le_disk {n : ℕ} {x : Fin n → Point2D} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    (volume (convexHull ℝ (Set.range x))).toReal ≤ Real.pi * ρ ^ 2 := by
  let D : Set Point2D := Metric.closedBall 0 ρ
  have hpoints : Set.range x ⊆ D := by
    rintro p ⟨i, rfl⟩
    change dist (x i) 0 ≤ ρ
    rw [dist_zero_right]
    exact hbound i
  have hsubset : convexHull ℝ (Set.range x) ⊆ D :=
    convexHull_min hpoints (convex_closedBall 0 ρ)
  have hmeasure : volume (convexHull ℝ (Set.range x)) ≤ volume D :=
    measure_mono hsubset
  have hfinite : volume D ≠ ∞ := by
    change volume (Metric.closedBall (0 : Point2D) ρ) ≠ ∞
    rw [volume_planarClosedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfinite hmeasure
  change (volume (convexHull ℝ (Set.range x))).toReal ≤
    (volume (Metric.closedBall (0 : Point2D) ρ)).toReal at hreal
  rw [volume_planarClosedBall] at hreal
  calc
    (volume (convexHull ℝ (Set.range x))).toReal ≤ ρ ^ 2 * Real.pi := by
      simpa [ENNReal.toReal_ofReal, hρ, Real.pi_pos.le] using hreal
    _ = Real.pi * ρ ^ 2 := by ring

/-- Finite disjoint open disks contained in a measurable planar region have
total area at most the region's measure. -/
theorem sum_volume_planarBall_le {n : ℕ} {r : ℝ} {x : Fin n → Point2D}
    {K : Set Point2D}
    (hsub : ∀ i, Metric.ball (x i) r ⊆ K)
    (hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint
      (fun i => Metric.ball (x i) r)) :
    (Fintype.card (Fin n) : ℝ≥0∞) *
        (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) ≤ volume K := by
  let s : Finset (Fin n) := Finset.univ
  have hsum : (∑ i ∈ s, volume (Metric.ball (x i) r)) =
      volume (⋃ i ∈ s, Metric.ball (x i) r) :=
    (measure_biUnion_finset (by simpa [s] using hdisj)
      (fun i _ => measurableSet_planarBall (x i) r)).symm
  have hconst : (Fintype.card (Fin n) : ℝ≥0∞) *
      (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) =
        ∑ i ∈ s, volume (Metric.ball (x i) r) := by
    simp [s, Finset.sum_const, nsmul_eq_mul]
  calc
    (Fintype.card (Fin n) : ℝ≥0∞) *
        (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) =
        ∑ i ∈ s, volume (Metric.ball (x i) r) := hconst
    _ = volume (⋃ i ∈ s, Metric.ball (x i) r) := hsum
    _ ≤ volume K := measure_mono (by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
      exact hsub i hyi)

/-- Any finite equal-radius packing in the computational plane obeys the
area bound for its containing region. The open balls are used for additivity;
the closed-ball containment in `IsBallPacking` supplies their inclusion. -/
theorem IsBallPacking.area_bound {n : ℕ} {r : ℝ} {x : Fin n → Point2D}
    {K : Set Point2D} (h : IsBallPacking K r x) :
    (Fintype.card (Fin n) : ℝ≥0∞) *
        (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) ≤ volume K := by
  apply sum_volume_planarBall_le
  · intro i z hz
    exact h.2.1 i (Metric.ball_subset_closedBall hz)
  · intro i _ j _ hij
    exact h.2.2 i j hij

end ComputationalGeometry
