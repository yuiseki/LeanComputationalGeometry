import LeanComputationalGeometry.Distance

/-!
# Lines

Lines are Mathlib's `line[ℝ, a, b]` (`affineSpan ℝ {a, b}`); no new line type is introduced.

* `mem_line_iff_orient`: for `a ≠ b`, `p` is on the line through `a` and `b` exactly when
  `orient a b p = 0`, so line membership is decided by the exact orientation test;
* `lineInter a b c d`: the intersection of the lines `ab` and `cd`, defined when they are not
  parallel (`cross (b - a) (d - c) ≠ 0`). It lies on both lines (`lineInter_mem_left`,
  `lineInter_mem_right`) and is their only common point (`eq_lineInter`). Parallel lines (the
  degenerate case `cross (b - a) (d - c) = 0`) are excluded by hypothesis; for them the formula
  divides by zero and no claim is made.
-/

namespace ComputationalGeometry

open Point2D

/-- Membership in a line is the orientation test. -/
theorem mem_line_iff_orient {a b p : Point2D} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ orient a b p = 0 := by
  rw [orient_eq_zero_iff_collinear]
  constructor
  · intro h
    have := collinear_insert_of_mem_affineSpan_pair h
    have hset : ({p, a, b} : Set Point2D) = {a, b, p} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at this
  · intro h
    exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab

/-- The intersection point of the lines `ab` and `cd`, for non-parallel lines. -/
noncomputable def lineInter (a b c d : Point2D) : Point2D :=
  a + (cross (c - a) (d - c) / cross (b - a) (d - c)) • (b - a)

theorem orient_lineInter_left (a b c d : Point2D) : orient a b (lineInter a b c d) = 0 := by
  simp only [lineInter, orient, cross, x_sub, y_sub, x_add, y_add, x_smul, y_smul]
  ring

theorem orient_lineInter_right {a b c d : Point2D} (h : cross (b - a) (d - c) ≠ 0) :
    orient c d (lineInter a b c d) = 0 := by
  have e : orient c d (lineInter a b c d) = cross (c - a) (d - c) -
      (cross (c - a) (d - c) / cross (b - a) (d - c)) * cross (b - a) (d - c) := by
    simp only [lineInter, orient, cross, x_sub, y_sub, x_add, y_add, x_smul, y_smul]
    ring
  rw [e, div_mul_cancel₀ _ h, sub_self]

theorem lineInter_mem_left {a b c d : Point2D} (h : cross (b - a) (d - c) ≠ 0) :
    lineInter a b c d ∈ line[ℝ, a, b] := by
  have hab : a ≠ b := by
    rintro rfl; apply h; simp [cross]
  exact (mem_line_iff_orient hab).mpr (orient_lineInter_left a b c d)

theorem lineInter_mem_right {a b c d : Point2D} (h : cross (b - a) (d - c) ≠ 0) :
    lineInter a b c d ∈ line[ℝ, c, d] := by
  have hcd : c ≠ d := by
    rintro rfl; apply h; simp [cross]
  exact (mem_line_iff_orient hcd).mpr (orient_lineInter_right h)

/-- Two non-parallel lines meet in exactly one point. -/
theorem eq_lineInter {a b c d p : Point2D} (h : cross (b - a) (d - c) ≠ 0)
    (h₁ : orient a b p = 0) (h₂ : orient c d p = 0) : p = lineInter a b c d := by
  have e₁ := orient_lineInter_left a b c d
  have e₂ := orient_lineInter_right h
  set q := lineInter a b c d
  -- `p - q` is parallel to both lines, which are not parallel to each other
  have k₁ : (b.x - a.x) * (p.y - q.y) - (b.y - a.y) * (p.x - q.x) = 0 := by
    simp only [orient, cross, x_sub, y_sub] at h₁ e₁; linear_combination h₁ - e₁
  have k₂ : (d.x - c.x) * (p.y - q.y) - (d.y - c.y) * (p.x - q.x) = 0 := by
    simp only [orient, cross, x_sub, y_sub] at h₂ e₂; linear_combination h₂ - e₂
  have hD : (b.x - a.x) * (d.y - c.y) - (b.y - a.y) * (d.x - c.x) ≠ 0 := h
  have hx : ((b.x - a.x) * (d.y - c.y) - (b.y - a.y) * (d.x - c.x)) * (p.x - q.x) = 0 := by
    linear_combination (d.x - c.x) * k₁ - (b.x - a.x) * k₂
  have hy : ((b.x - a.x) * (d.y - c.y) - (b.y - a.y) * (d.x - c.x)) * (p.y - q.y) = 0 := by
    linear_combination (d.y - c.y) * k₁ - (b.y - a.y) * k₂
  apply Point2D.ext
  · have := (mul_eq_zero.mp hx).resolve_left hD; linarith
  · have := (mul_eq_zero.mp hy).resolve_left hD; linarith

/-- In Mathlib's terms: two non-parallel lines meet exactly at `lineInter`. -/
theorem mem_line_inter_iff {a b c d p : Point2D} (h : cross (b - a) (d - c) ≠ 0) :
    p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ↔ p = lineInter a b c d := by
  have hab : a ≠ b := by rintro rfl; apply h; simp [cross]
  have hcd : c ≠ d := by rintro rfl; apply h; simp [cross]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact eq_lineInter h ((mem_line_iff_orient hab).mp h₁) ((mem_line_iff_orient hcd).mp h₂)
  · rintro rfl
    exact ⟨lineInter_mem_left h, lineInter_mem_right h⟩

end ComputationalGeometry
