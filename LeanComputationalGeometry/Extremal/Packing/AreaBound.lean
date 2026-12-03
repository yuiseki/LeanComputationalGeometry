import LeanComputationalGeometry.Point
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Lebesgue area of planar disks -/

namespace ComputationalGeometry

open MeasureTheory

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

end ComputationalGeometry
