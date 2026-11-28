import LeanComputationalGeometry.Line
import LeanComputationalGeometry.Segment

/-!
# The closest point of a segment

For a segment `a b` and a point `p`, the closest point of the segment is the projection onto the
line, clamped to the segment: `closestOnSeg a b p = lineMap a b (clamp t)` with
`t = ⟪p - a, b - a⟫ / |b - a|²` (`closestOnSeg`). For a degenerate segment (`a = b`) it is `a`.

* `sqDist_lineMap`: along the line, `|p - (a + s (b - a))|² = |p - proj|² + |b - a|² (s - t)²`;
* `closestOnSeg_mem`: the closest point is on the segment (Mathlib's `segment ℝ a b`);
* `dist_closestOnSeg_le`: it is at least as close to `p` as every point of the segment, so
  `segSqDist a b p = sqDist p (closestOnSeg a b p)` is the squared distance from `p` to the
  segment (`segSqDist_le`, `segSqDist_eq_iInf`-style statement `exists_segSqDist`).
-/

namespace ComputationalGeometry

open Point2D

/-- The parameter of the projection of `p` onto the line `a b` (`0` when `a = b`). -/
noncomputable def projParam (a b p : Point2D) : ℝ := dot (p - a) (b - a) / sqDist b a

/-- `t` clamped to `[0, 1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The point of the segment `a b` closest to `p`. -/
noncomputable def closestOnSeg (a b p : Point2D) : Point2D :=
  AffineMap.lineMap a b (clamp01 (projParam a b p))

/-- The squared distance from `p` to the segment `a b`. -/
noncomputable def segSqDist (a b p : Point2D) : ℝ := sqDist p (closestOnSeg a b p)

theorem closestOnSeg_mem (a b p : Point2D) : closestOnSeg a b p ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  exact ⟨_, clamp01_mem _, rfl⟩

/-- Squared distance along the line through `a` and `b`. -/
theorem sqDist_lineMap {a b : Point2D} (hab : a ≠ b) (p : Point2D) (s : ℝ) :
    sqDist p (AffineMap.lineMap a b s) =
      sqDist p (AffineMap.lineMap a b (projParam a b p)) +
        sqDist b a * (s - projParam a b p) ^ 2 := by
  have hd : sqDist b a ≠ 0 := fun h => hab ((sqDist_eq_zero b a).mp h).symm
  simp only [projParam, sqDist, dot, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, x_add,
    y_add, x_smul, y_smul, x_sub, y_sub] at hd ⊢
  field_simp
  ring

/-- Clamping to `[0, 1]` moves `t` no farther from any `s ∈ [0, 1]`... the other way: every
`s ∈ [0, 1]` is at least as far from `t` as `clamp01 t`. -/
theorem sq_sub_clamp01_le {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (clamp01 t - t) ^ 2 ≤ (s - t) ^ 2 := by
  obtain ⟨hs0, hs1⟩ := hs
  unfold clamp01
  rcases le_total t 0 with ht | ht
  · rw [min_eq_right (by linarith), max_eq_left ht]; nlinarith
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht]; nlinarith
    · rw [min_eq_left ht1, max_eq_right zero_le_one]; nlinarith

/-- **The closest point of a segment.** -/
theorem dist_closestOnSeg_le (a b p : Point2D) {q : Point2D} (hq : q ∈ segment ℝ a b) :
    dist p (closestOnSeg a b p) ≤ dist p q := by
  by_cases hab : a = b
  · subst hab
    rw [segment_same] at hq
    rw [Set.mem_singleton_iff.mp hq]
    simp [closestOnSeg]
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  rw [dist_le_dist_iff_sqDist, closestOnSeg, sqDist_lineMap hab p (clamp01 _),
    sqDist_lineMap hab p s]
  have := sq_sub_clamp01_le (t := projParam a b p) hs
  have hpos : 0 ≤ sqDist b a := sqDist_nonneg b a
  nlinarith

theorem segSqDist_le (a b p : Point2D) {q : Point2D} (hq : q ∈ segment ℝ a b) :
    segSqDist a b p ≤ sqDist p q := by
  rw [segSqDist, ← dist_le_dist_iff_sqDist]; exact dist_closestOnSeg_le a b p hq

/-- `segSqDist` is attained and least: it is the squared distance from `p` to the segment. -/
theorem isLeast_segSqDist (a b p : Point2D) :
    IsLeast ((fun q => sqDist p q) '' segment ℝ a b) (segSqDist a b p) :=
  ⟨⟨_, closestOnSeg_mem a b p, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact segSqDist_le a b p hq⟩

end ComputationalGeometry
