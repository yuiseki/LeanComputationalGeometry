import LeanComputationalGeometry.Extremal.Packing.Compactness
import LeanComputationalGeometry.Extremal.Packing.DiskGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-! # Circle-in-circle packing as a unit-disk maximin problem -/

namespace ComputationalGeometry

open Pointwise

/-- The maximum minimum separation of `n` points in the unit disk of the
computational plane. -/
noncomputable def unitDiskMaxSeparation (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  maxSeparation (K := Metric.closedBall (0 : Point2D) 1) (n := n) hn
    (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)

set_option maxHeartbeats 400000

/-- For a container of radius greater than one, packing unit circles is
equivalent to separating their centers in the dilated unit disk. The
feasibility threshold is the unit-disk maximin separation scaled by `R - 1`.
The separate `R ≤ 1` case is impossible for `n ≥ 2`. -/
theorem exists_circleInCirclePacking_iff_unitDiskMaxSeparation
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 < R) :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      2 ≤ (R - 1) * unitDiskMaxSeparation n hn := by
  let hK : IsCompact (Metric.closedBall (0 : Point2D) 1) :=
    isCompact_closedBall (0 : Point2D) 1
  let hne : (Metric.closedBall (0 : Point2D) 1).Nonempty :=
    ⟨0, by simp [Metric.mem_closedBall]⟩
  have hc : 0 < R - 1 := by linarith
  have hball : (R - 1) • Metric.closedBall (0 : Point2D) 1 =
      Metric.closedBall 0 (R - 1) :=
    smul_unitClosedBall_of_nonneg (E := Point2D) (by linarith)
  rw [show (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      ∃ x : Fin n → Point2D, IsSep (Metric.closedBall (0 : Point2D) (R - 1)) 2 x by
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨x, (by
            constructor
            · intro i
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hx.1 i
            · exact hx.2)⟩
        · rintro ⟨x, hx⟩
          refine ⟨x, ?_⟩
          constructor
          · intro i
            have hi := hx.1 i
            simpa [Metric.mem_closedBall, dist_zero_right] using hi
          · exact hx.2]
  rw [← hball]
  simpa [unitDiskMaxSeparation] using
    (exists_isSep_smul_iff (K := Metric.closedBall (0 : Point2D) 1) hn hK hne hc
      (δ := 2))

end ComputationalGeometry
