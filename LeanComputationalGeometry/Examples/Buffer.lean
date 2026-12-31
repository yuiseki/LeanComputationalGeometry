import LeanComputationalGeometry.BufferArc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Examples: the corners of a buffer are round

The square with side `2`, grown by `1`. The point `(3, 1)` beside a side is reached; the point `(3, 3)`
beyond the corner, where the shifted sides would meet, is not.

With eight pieces to a quarter turn and a distance of `1000`, a full circle of chords misses less than `5`,
and a corner whose number of pieces is rounded less than `11`.
-/

namespace ComputationalGeometry.Examples

open Point2D
open RawPolygon (ofList)

/-- The square with corners `(0, 0)` and `(2, 2)`. -/
noncomputable def bufferSquare : RawPolygon := ofList [mk 0 0, mk 2 0, mk 2 2, mk 0 2]

theorem side_mem_buffer : mk 3 1 ∈ buffer 1 bufferSquare.region := by
  refine (bufferSquare.mem_buffer_region zero_le_one _).mpr (Or.inr ⟨(1 : Fin 4), ?_⟩)
  refine (segSqDist_le _ _ _ (q := mk 2 1) ?_).trans (by norm_num [sqDist])
  change mk 2 1 ∈ segment ℝ (mk 2 0) (mk 2 2)
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩

theorem vertex_bufferSquare (i : Fin 4) :
    (bufferSquare.vertex i).x ≤ 2 ∧ (bufferSquare.vertex i).y ≤ 2 := by
  fin_cases i
  · change (mk 0 0).x ≤ 2 ∧ (mk 0 0).y ≤ 2; norm_num
  · change (mk 2 0).x ≤ 2 ∧ (mk 2 0).y ≤ 2; norm_num
  · change (mk 2 2).x ≤ 2 ∧ (mk 2 2).y ≤ 2; norm_num
  · change (mk 0 2).x ≤ 2 ∧ (mk 0 2).y ≤ 2; norm_num

theorem corner_not_mem_buffer : mk 3 3 ∉ buffer 1 bufferSquare.region := by
  rw [bufferSquare.mem_buffer_region zero_le_one]
  rintro (h | ⟨i, h⟩)
  · exact bufferSquare.not_mem_region_of_right (fun i => by
      have := (vertex_bufferSquare i).1
      rw [x_mk]; linarith) h
  · obtain ⟨s, t, hs, ht, hst, he⟩ := closestOnSeg_mem (bufferSquare.vertex i)
      (bufferSquare.vertex (bufferSquare.next i)) (mk 3 3)
    have h1 := vertex_bufferSquare i
    have h2 := vertex_bufferSquare (bufferSquare.next i)
    rw [segSqDist, ← he] at h
    simp only [sqDist, x_mk, y_mk, x_add, y_add, x_smul, y_smul] at h
    have hx : s * (bufferSquare.vertex i).x + t * (bufferSquare.vertex (bufferSquare.next i)).x ≤ 2 := by
      nlinarith [h1.1, h2.1]
    have hy : s * (bufferSquare.vertex i).y + t * (bufferSquare.vertex (bufferSquare.next i)).y ≤ 2 := by
      nlinarith [h1.2, h2.2]
    nlinarith

theorem circle_error_1000 : 1000 - 1000 * Real.cos (Real.pi / (32 : ℕ)) < 5 := by
  have h := arc_error_le (r := 1000) (by norm_num) 32
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  push_cast at h ⊢
  nlinarith

theorem corner_error_1000 {T : ℝ} (hT : 0 ≤ T) :
    1000 - 1000 * Real.cos (T / (max 1 ⌊T / (Real.pi / (2 * (8 : ℕ))) + 1 / 2⌋₊ : ℕ) / 2) < 11 := by
  have h := corner_error_le (r := 1000) (by norm_num) hT (m := 8) (by norm_num)
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  refine h.trans_lt ?_
  push_cast
  nlinarith

end ComputationalGeometry.Examples
