import LeanComputationalGeometry.ExactRational
import LeanComputationalGeometry.Segment
import Mathlib.Analysis.Convex.Segment

/-!
# Exact segment intersection: the point or the overlap

`segInterQ a b c d` computes, in exact rational arithmetic, the intersection of the closed segments
`[a, b]` and `[c, d]`: empty, one point, or a nondegenerate overlap segment `[p, q]`. Every case is
covered, degenerate segments (`a = b`, `c = d`) included. The main theorem `segInterQ_toSet` says
the computed object denotes exactly `segment ℝ a b ∩ segment ℝ c d`, and `segInterQ_overlap_ne`
that an overlap is nondegenerate.

How it is computed, for `a ≠ b` (`segInterCore`), with `v = b - a`, `w = d - c`, `e = c - a` and
`D = v × w`:

* `D ≠ 0` (lines cross): Cramer's rule gives the parameters `t = (e × w) / D` on `[a, b]` and
  `u = (e × v) / D` on `[c, d]` of the unique common point of the lines (`cramer_eq`,
  `cramer_unique`); the segments meet iff both lie in `[0, 1]`;
* `D = 0` and `c` off the line `a b`: parallel lines, no intersection (`disjoint_of_parallel`);
* `D = 0` and `c` on it: all four points are on the line, `c` and `d` sit at parameters
  `tc = (e · v) / |v|²`, `td`, and the intersection is the image of
  `[0, 1] ∩ uIcc tc td = [max 0 (min tc td), min 1 (max tc td)]` (`inter_collinear`).

For `a = b` the roles are swapped, and for two degenerate segments the points are compared.
-/

namespace ComputationalGeometry

open Set Point2D

/-- The result of intersecting two segments. -/
inductive SegInter
  | empty
  | point (p : QPoint)
  | overlap (p q : QPoint)
  deriving DecidableEq, Repr

/-- The set a result denotes. -/
noncomputable def SegInter.toSet : SegInter → Set Point2D
  | .empty => ∅
  | .point p => {p.toPoint2D}
  | .overlap p q => segment ℝ p.toPoint2D q.toPoint2D

/-- The first coordinate of a point on a line. -/
theorem lineMap_x (p q : Point2D) (t : ℝ) : (AffineMap.lineMap p q t).x = p.x + t * (q.x - p.x) := by
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; ring

theorem lineMap_y (p q : Point2D) (t : ℝ) : (AffineMap.lineMap p q t).y = p.y + t * (q.y - p.y) := by
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; ring

theorem mem_segment_iff_lineMap {p q x : Point2D} :
    x ∈ segment ℝ p q ↔ ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t = x := by
  rw [segment_eq_image_lineMap]; rfl

/-! ## Crossing lines: Cramer's rule -/

section Real

variable {a b c d : Point2D}

/-- The two Cramer parameters give the same point. -/
theorem cramer_eq (hD : cross (b - a) (d - c) ≠ 0) :
    AffineMap.lineMap a b (cross (c - a) (d - c) / cross (b - a) (d - c)) =
      AffineMap.lineMap c d (cross (c - a) (b - a) / cross (b - a) (d - c)) := by
  apply Point2D.ext <;> simp only [lineMap_x, lineMap_y] <;> field_simp <;>
    simp only [cross, x_sub, y_sub] <;> ring

/-- A common point of the two lines has the Cramer parameters. -/
theorem cramer_unique (hD : cross (b - a) (d - c) ≠ 0) {s u : ℝ}
    (h : AffineMap.lineMap a b s = AffineMap.lineMap c d u) :
    s = cross (c - a) (d - c) / cross (b - a) (d - c) ∧
      u = cross (c - a) (b - a) / cross (b - a) (d - c) := by
  have hx := congrArg Point2D.x h
  have hy := congrArg Point2D.y h
  simp only [lineMap_x, lineMap_y] at hx hy
  constructor <;> rw [eq_div_iff hD] <;> simp only [cross, x_sub, y_sub]
  · linear_combination (d.y - c.y) * hx - (d.x - c.x) * hy
  · linear_combination (b.y - a.y) * hx - (b.x - a.x) * hy

/-- **Crossing segments.** With `D ≠ 0` the segments meet exactly in the Cramer point when both
parameters are in `[0, 1]`, and not at all otherwise. -/
theorem inter_of_cross_ne_zero (hD : cross (b - a) (d - c) ≠ 0) :
    segment ℝ a b ∩ segment ℝ c d =
      if cross (c - a) (d - c) / cross (b - a) (d - c) ∈ Icc (0 : ℝ) 1 ∧
          cross (c - a) (b - a) / cross (b - a) (d - c) ∈ Icc (0 : ℝ) 1 then
        {AffineMap.lineMap a b (cross (c - a) (d - c) / cross (b - a) (d - c))}
      else ∅ := by
  ext x
  simp only [mem_inter_iff, mem_segment_iff_lineMap]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨u, hu, hsu⟩⟩
    obtain ⟨rfl, rfl⟩ := cramer_unique hD hsu.symm
    rw [ite_eq_left (by exact ⟨hs, hu⟩)]; rfl
  · intro hx
    split_ifs at hx with hc
    · rw [mem_singleton_iff] at hx; subst hx
      exact ⟨⟨_, hc.1, rfl⟩, ⟨_, hc.2, (cramer_eq hD).symm⟩⟩
    · exact absurd hx (notMem_empty x)

/-- **Parallel lines.** With `D = 0` and `c` off the line `a b`, the segments are disjoint. -/
theorem disjoint_of_parallel (hD : cross (b - a) (d - c) = 0) (hc : orient a b c ≠ 0) :
    segment ℝ a b ∩ segment ℝ c d = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_segment_iff_lineMap, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨s, -, rfl⟩ ⟨u, -, hsu⟩
  apply hc
  have hx := congrArg Point2D.x hsu
  have hy := congrArg Point2D.y hsu
  simp only [lineMap_x, lineMap_y] at hx hy
  simp only [orient, cross, x_sub, y_sub] at hD ⊢
  linear_combination (b.x - a.x) * hy - (b.y - a.y) * hx - u * hD

/-- A point on the line `a b` is the point at its projection parameter. -/
theorem eq_lineMap_of_orient_eq_zero (hab : a ≠ b) (hc : orient a b c = 0) :
    c = AffineMap.lineMap a b (dot (c - a) (b - a) / dot (b - a) (b - a)) := by
  have hL : dot (b - a) (b - a) ≠ 0 := by
    intro h
    apply hab
    simp only [dot, x_sub, y_sub] at h
    have h1 : b.x - a.x = 0 := by nlinarith [sq_nonneg (b.x - a.x), sq_nonneg (b.y - a.y)]
    have h2 : b.y - a.y = 0 := by nlinarith [sq_nonneg (b.x - a.x), sq_nonneg (b.y - a.y)]
    exact Point2D.ext (by linarith) (by linarith)
  simp only [orient, cross, x_sub, y_sub] at hc
  apply Point2D.ext <;> simp only [lineMap_x, lineMap_y] <;>
    rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hL] <;> simp only [dot, x_sub, y_sub]
  · linear_combination -(b.y - a.y) * hc
  · linear_combination (b.x - a.x) * hc

/-- **Collinear segments.** If `c` and `d` sit at parameters `tc`, `td` on the line `a b`, the
intersection is the image of `[max 0 (min tc td), min 1 (max tc td)]`. -/
theorem inter_collinear (hab : a ≠ b) {tc td : ℝ} (hc : c = AffineMap.lineMap a b tc)
    (hd : d = AffineMap.lineMap a b td) :
    segment ℝ a b ∩ segment ℝ c d =
      AffineMap.lineMap a b '' Icc (max 0 (min tc td)) (min 1 (max tc td)) := by
  have h1 : segment ℝ a b = AffineMap.lineMap a b '' segment ℝ (0 : ℝ) 1 := by
    rw [image_segment]; simp
  have h2 : segment ℝ c d = AffineMap.lineMap a b '' segment ℝ tc td := by
    rw [image_segment, hc, hd]
  rw [h1, h2, ← image_inter (AffineMap.lineMap_injective ℝ hab), segment_eq_uIcc,
    segment_eq_uIcc, uIcc_of_le zero_le_one, uIcc, Icc_inter_Icc]

end Real

/-! ## The exact algorithm -/

/-- Rational dot product of `b - a` and `d - c`, cast. -/
theorem dot_toPoint2D_Q' (a b c d : QPoint) :
    dot (b.toPoint2D - a.toPoint2D) (d.toPoint2D - c.toPoint2D) = (dotQ a b c d : ℝ) := by
  simp only [dot, dotQ, x_sub, y_sub, QPoint.x_toPoint2D, QPoint.y_toPoint2D]; push_cast; ring

/-- The intersection for `a ≠ b`. -/
def segInterCore (a b c d : QPoint) : SegInter :=
  let D := crossQ (b.x - a.x) (b.y - a.y) (d.x - c.x) (d.y - c.y)
  if D ≠ 0 then
    let t := crossQ (c.x - a.x) (c.y - a.y) (d.x - c.x) (d.y - c.y) / D
    let u := crossQ (c.x - a.x) (c.y - a.y) (b.x - a.x) (b.y - a.y) / D
    if 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 then .point (lineMapQ a b t) else .empty
  else if orientQ a b c ≠ 0 then .empty
  else
    let L := dotQ a b a b
    let tc := dotQ a c a b / L
    let td := dotQ a d a b / L
    let lo := max 0 (min tc td)
    let hi := min 1 (max tc td)
    if hi < lo then .empty
    else if lo = hi then .point (lineMapQ a b lo)
    else .overlap (lineMapQ a b lo) (lineMapQ a b hi)

/-- **Exact segment intersection**, every case. -/
def segInterQ (a b c d : QPoint) : SegInter :=
  if a ≠ b then segInterCore a b c d
  else if c ≠ d then segInterCore c d a b
  else if a = c then .point a else .empty

theorem cast_icc {t : ℚ} : ((t : ℝ) ∈ Icc (0 : ℝ) 1) ↔ 0 ≤ t ∧ t ≤ 1 := by
  simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem segInterCore_toSet {a b : QPoint} (hab : a ≠ b) (c d : QPoint) :
    (segInterCore a b c d).toSet =
      segment ℝ a.toPoint2D b.toPoint2D ∩ segment ℝ c.toPoint2D d.toPoint2D := by
  have hab' : a.toPoint2D ≠ b.toPoint2D := fun h => hab (QPoint.toPoint2D_injective h)
  have hD := cross_toPoint2D_Q a b c d
  unfold segInterCore
  simp only
  split_ifs with h0 h1 h2 h3 h4
  · -- crossing, inside
    rw [inter_of_cross_ne_zero (by rw [hD]; exact_mod_cast h0), cross_toPoint2D_Q a c c d,
      cross_toPoint2D_Q a c a b, hD]
    rw [ite_eq_left (by push_cast [← Rat.cast_div]; exact ⟨cast_icc.mpr ⟨h1.1, h1.2.1⟩,
      cast_icc.mpr ⟨h1.2.2.1, h1.2.2.2⟩⟩)]
    simp only [SegInter.toSet, lineMap_toPoint2D_Q]; push_cast; rfl
  · -- crossing, outside
    rw [inter_of_cross_ne_zero (by rw [hD]; exact_mod_cast h0), cross_toPoint2D_Q a c c d,
      cross_toPoint2D_Q a c a b, hD]
    rw [ite_eq_right]
    · rfl
    · intro hc; apply h1
      rw [← Rat.cast_div, ← Rat.cast_div, cast_icc, cast_icc] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩
  · -- parallel
    push Not at h0
    rw [disjoint_of_parallel (by rw [hD]; exact_mod_cast h0)
      (by rw [orient_toPoint2D_Q]; exact_mod_cast h2)]
    rfl
  all_goals
    push Not at h0 h2
    have hDr : cross (b.toPoint2D - a.toPoint2D) (d.toPoint2D - c.toPoint2D) = 0 := by
      rw [hD]; exact_mod_cast h0
    have hcr : orient a.toPoint2D b.toPoint2D c.toPoint2D = 0 := by
      rw [orient_toPoint2D_Q]; exact_mod_cast h2
    have hdr : orient a.toPoint2D b.toPoint2D d.toPoint2D = 0 := by
      simp only [orient, cross, x_sub, y_sub] at hDr hcr ⊢; linear_combination hcr + hDr
    have ec := eq_lineMap_of_orient_eq_zero hab' hcr
    have ed := eq_lineMap_of_orient_eq_zero hab' hdr
    rw [dot_toPoint2D_Q', dot_toPoint2D_Q', ← Rat.cast_div] at ec ed
    rw [inter_collinear hab' ec ed]
    have hcast : ∀ t₁ t₂ : ℚ, max (0 : ℝ) (min (t₁ : ℝ) t₂) = ((max 0 (min t₁ t₂) : ℚ) : ℝ) ∧
        min (1 : ℝ) (max (t₁ : ℝ) t₂) = ((min 1 (max t₁ t₂) : ℚ) : ℝ) := fun _ _ => by
      constructor <;> push_cast <;> rfl
    rw [(hcast _ _).1, (hcast _ _).2]
  · -- empty interval
    rw [Icc_eq_empty (by exact_mod_cast not_le.mpr h3)]; simp [SegInter.toSet]
  · -- a single point
    rw [h4, Icc_self, image_singleton]; simp only [SegInter.toSet, lineMap_toPoint2D_Q]
  · -- an overlap
    simp only [SegInter.toSet, lineMap_toPoint2D_Q]
    rw [← image_segment, segment_eq_uIcc, uIcc_of_le (by exact_mod_cast not_lt.mp h3)]

/-- **Exact segment intersection.** The computed result denotes exactly the intersection of the
two closed segments, in every case. -/
theorem segInterQ_toSet (a b c d : QPoint) :
    (segInterQ a b c d).toSet =
      segment ℝ a.toPoint2D b.toPoint2D ∩ segment ℝ c.toPoint2D d.toPoint2D := by
  unfold segInterQ
  split_ifs with h1 h2 h3
  · exact segInterCore_toSet h1 c d
  · rw [segInterCore_toSet h2, inter_comm]
  · push Not at h1 h2; subst h1 h2 h3
    simp [SegInter.toSet]
  · push Not at h1 h2; subst h1 h2
    simp only [SegInter.toSet, segment_same]
    rw [eq_comm, singleton_inter_eq_empty, mem_singleton_iff]
    exact fun h => h3 (QPoint.toPoint2D_injective h)

theorem segInterCore_overlap_ne {a b c d p q : QPoint} (hab : a ≠ b)
    (h : segInterCore a b c d = .overlap p q) : p ≠ q := by
  unfold segInterCore at h
  simp only at h
  split_ifs at h with h0 h1 h2 h3 h4
  cases h
  intro e
  apply h4
  have := congrArg QPoint.toPoint2D e
  rw [lineMap_toPoint2D_Q, lineMap_toPoint2D_Q] at this
  have hab' : a.toPoint2D ≠ b.toPoint2D := fun h => hab (QPoint.toPoint2D_injective h)
  exact_mod_cast AffineMap.lineMap_injective ℝ hab' this

/-- An overlap is a nondegenerate segment. -/
theorem segInterQ_overlap_ne {a b c d p q : QPoint} (h : segInterQ a b c d = .overlap p q) :
    p ≠ q := by
  unfold segInterQ at h
  split_ifs at h with h1 h2
  · exact segInterCore_overlap_ne h1 h
  · exact segInterCore_overlap_ne h2 h

end ComputationalGeometry
