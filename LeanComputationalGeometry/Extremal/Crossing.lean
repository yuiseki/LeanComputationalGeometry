import LeanComputationalGeometry.Extremal.OrderType
import LeanComputationalGeometry.Extremal.Fan
import LeanComputationalGeometry.Exact

/-!
# The rectilinear crossing number

A straight-line drawing of `Kₙ` on points `x : Fin n → Point2D` with no three
on a line (`NoThreeCollinear`); two edges cross when they share no vertex and
their closed segments meet (`Intersects`, from `Segment.lean`), each pair of
edges counted once (`crossingPairs`). This restates Leaps in Bounds'
`RectilinearCrossing` statement for this library's plane.

- In general position a pair of disjoint edges crosses exactly when each
  separates the ends of the other (`intersects_seg_iff`, from
  `intersects_iff_crossTest_of_generalPosition`), so the crossings depend only
  on the order type; and four points give a crossing exactly when they are in
  convex position, with at most one crossing pair (`convexPosition4_iff`).
- `klein`: among five points two disjoint pairs cross. It is reduced to signs:
  the three-term Grassmann–Plücker relation (`orient_plucker`) forbids its
  three nonzero terms from sharing a sign, and `klein_bool` checks by `decide`
  that the resulting five conditions on the `2^10` sign assignments of the ten
  triples force a crossing pair. The reduction is sound because every real
  configuration satisfies the conditions (`gp_of`); the converse
  (realizability of the 384 admissible assignments) is not needed or claimed.
- `crossings_ge_one`: `cr̄(K₅) ≥ 1`; `crossings_six_ge_three`: `cr̄(K₆) ≥ 3`,
  by double counting over the six 5-point subconfigurations.
- `crossings_eq_card_convexQuads`: in general position the crossings are
  the 4-point subconfigurations in convex position.
- `sum_crossings_succAbove`: summed over the `n + 1` ways to leave out a
  point, the subconfigurations' crossings count each crossing `n - 3` times;
  hence `crossings_lower_succ`, a lower bound for `n + 1` points from one for
  `n`, and `cr̄(K₇) ≥ 7` (`crossings_seven_ge_seven`; the true value 9 needs
  more than averaging).
-/

namespace ComputationalGeometry

open Point2D

/-- The sign of a real number, as a boolean. -/
noncomputable def sg (x : ℝ) : Bool := decide (0 < x)

/-- Three nonzero terms with sum 0 don't all have the same sign. -/
def gpClause (t₁ t₂ t₃ : Bool) : Bool := !(t₁ && t₂ && t₃) && !(!t₁ && !t₂ && !t₃)

/-- Two pairs of opposite signs. -/
def crossCond (u v w z : Bool) : Bool := (u != v) && (w != z)

theorem sg_neg {x : ℝ} (hx : x ≠ 0) : sg (-x) = !sg x := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h.le, neg_pos.mpr h]
  · simp [h, not_lt.mpr (neg_nonpos.mpr h.le)]

theorem sg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sg (x * y) = (sg x == sg y) := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · simp [mul_pos_of_neg_of_neg h k, not_lt.mpr h.le, not_lt.mpr k.le]
  · simp [not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h.le k.le), not_lt.mpr h.le, k]
  · simp [not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h.le k.le), h, not_lt.mpr k.le]
  · simp [mul_pos h k, h, k]

theorem gp_bool {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (h : u + v + w = 0) :
    gpClause (sg u) (sg v) (sg w) = true := by
  unfold gpClause sg
  rcases lt_or_gt_of_ne hu with a | a <;> rcases lt_or_gt_of_ne hv with b | b <;>
    rcases lt_or_gt_of_ne hw with c | c <;>
    simp [a, b, c, not_lt.mpr a.le, not_lt.mpr b.le, not_lt.mpr c.le] <;> linarith

/-- The three-term Grassmann–Plücker relation as a sign condition. -/
theorem gp_of (a b c d e : Point2D) (h₁ : orient a b c ≠ 0) (h₂ : orient a d e ≠ 0)
    (h₃ : orient a b d ≠ 0) (h₄ : orient a c e ≠ 0) (h₅ : orient a b e ≠ 0)
    (h₆ : orient a c d ≠ 0) :
    gpClause (sg (orient a b c) == sg (orient a d e)) (!(sg (orient a b d) == sg (orient a c e)))
      (sg (orient a b e) == sg (orient a c d)) = true := by
  have id : orient a b c * orient a d e + -(orient a b d * orient a c e) +
      orient a b e * orient a c d = 0 := by linear_combination orient_plucker a b c d e
  have := gp_bool (mul_ne_zero h₁ h₂) (neg_ne_zero.mpr (mul_ne_zero h₃ h₄))
    (mul_ne_zero h₅ h₆) id
  rwa [sg_neg (mul_ne_zero h₃ h₄), sg_mul h₁ h₂, sg_mul h₃ h₄, sg_mul h₅ h₆] at this

theorem neg_of_sg_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : (sg x != sg y) = true) :
    x * y < 0 := by
  have : sg (x * y) = false := by rw [sg_mul hx hy]; simpa using h
  unfold sg at this
  simp only [decide_eq_false_iff_not, not_lt] at this
  exact lt_of_le_of_ne this (mul_ne_zero hx hy)

/-- Segments `ab` and `cd` meet when each separates the ends of the other. -/
theorem cross_of (a b c d : Point2D) (h₁ : orient a b c ≠ 0) (h₂ : orient a b d ≠ 0)
    (h₃ : orient c d a ≠ 0) (h₄ : orient c d b ≠ 0)
    (h : crossCond (sg (orient a b c)) (sg (orient a b d)) (sg (orient c d a))
      (sg (orient c d b)) = true) :
    Intersects (seg a b) (seg c d) := by
  simp only [crossCond, Bool.and_eq_true] at h
  exact (intersects_seg_iff h₁ h₂ h₃ h₄).mpr ⟨neg_of_sg_ne h₁ h₂ h.1, neg_of_sg_ne h₃ h₄ h.2⟩

/-- The finite core of Klein's theorem: every assignment of signs to the ten
triples of five points that satisfies the five three-term Grassmann–Plücker
sign conditions has two disjoint pairs that separate each other (checked over
all `2^10` assignments; 384 of them satisfy the conditions). -/
theorem klein_bool : ∀ s012 s013 s014 s023 s024 s034 s123 s124 s134 s234 : Bool,
    gpClause (s012 == s034) (!(s013 == s024)) (s014 == s023) = true →
    gpClause ((!s012) == s134) (!((!s013) == s124)) ((!s014) == s123) = true →
    gpClause (s012 == s234) (!((!s023) == (!s124))) ((!s024) == (!s123)) = true →
    gpClause (s013 == (!s234)) (!(s023 == (!s134))) ((!s034) == s123) = true →
    gpClause (s014 == s234) (!(s024 == s134)) (s034 == s124) = true →
    (crossCond s012 s013 s023 s123 ||
      (crossCond s012 s014 s024 s124 ||
      (crossCond s013 s014 s034 s134 ||
      (crossCond (!s012) s023 s013 (!s123) ||
      (crossCond (!s012) s024 s014 (!s124) ||
      (crossCond s023 s024 s034 s234 ||
      (crossCond (!s013) (!s023) s012 s123 ||
      (crossCond (!s013) s034 s014 (!s134) ||
      (crossCond (!s023) s034 s024 (!s234) ||
      (crossCond (!s014) (!s024) s012 s124 ||
      (crossCond (!s014) (!s034) s013 s134 ||
      (crossCond (!s024) (!s034) s023 s234 ||
      (crossCond s123 s124 s134 s234 ||
      (crossCond (!s123) s134 s124 (!s234) ||
      (crossCond (!s124) (!s134) s123 s234))))))))))))))) = true := by
  decide

set_option maxHeartbeats 2000000 in
/-- **Klein's theorem.** Among five points with no three on a line, two
disjoint pairs span crossing segments. -/
theorem klein (x : Fin 5 → Point2D) (hx : NoThreeCollinear x) :
    ∃ a b c d : Fin 5, a < b ∧ c < d ∧ a < c ∧ b ≠ c ∧ b ≠ d ∧
      Intersects (seg (x a) (x b)) (seg (x c) (x d)) := by
  have r021 : sg (orient (x 0) (x 2) (x 1)) = !sg (orient (x 0) (x 1) (x 2)) := by
    rw [show orient (x 0) (x 2) (x 1) = -orient (x 0) (x 1) (x 2) by simp only [orient_def]; ring, sg_neg (hx 0 1 2 (by decide) (by decide) (by decide))]
  have r031 : sg (orient (x 0) (x 3) (x 1)) = !sg (orient (x 0) (x 1) (x 3)) := by
    rw [show orient (x 0) (x 3) (x 1) = -orient (x 0) (x 1) (x 3) by simp only [orient_def]; ring, sg_neg (hx 0 1 3 (by decide) (by decide) (by decide))]
  have r032 : sg (orient (x 0) (x 3) (x 2)) = !sg (orient (x 0) (x 2) (x 3)) := by
    rw [show orient (x 0) (x 3) (x 2) = -orient (x 0) (x 2) (x 3) by simp only [orient_def]; ring, sg_neg (hx 0 2 3 (by decide) (by decide) (by decide))]
  have r041 : sg (orient (x 0) (x 4) (x 1)) = !sg (orient (x 0) (x 1) (x 4)) := by
    rw [show orient (x 0) (x 4) (x 1) = -orient (x 0) (x 1) (x 4) by simp only [orient_def]; ring, sg_neg (hx 0 1 4 (by decide) (by decide) (by decide))]
  have r042 : sg (orient (x 0) (x 4) (x 2)) = !sg (orient (x 0) (x 2) (x 4)) := by
    rw [show orient (x 0) (x 4) (x 2) = -orient (x 0) (x 2) (x 4) by simp only [orient_def]; ring, sg_neg (hx 0 2 4 (by decide) (by decide) (by decide))]
  have r043 : sg (orient (x 0) (x 4) (x 3)) = !sg (orient (x 0) (x 3) (x 4)) := by
    rw [show orient (x 0) (x 4) (x 3) = -orient (x 0) (x 3) (x 4) by simp only [orient_def]; ring, sg_neg (hx 0 3 4 (by decide) (by decide) (by decide))]
  have r102 : sg (orient (x 1) (x 0) (x 2)) = !sg (orient (x 0) (x 1) (x 2)) := by
    rw [show orient (x 1) (x 0) (x 2) = -orient (x 0) (x 1) (x 2) by simp only [orient_def]; ring, sg_neg (hx 0 1 2 (by decide) (by decide) (by decide))]
  have r103 : sg (orient (x 1) (x 0) (x 3)) = !sg (orient (x 0) (x 1) (x 3)) := by
    rw [show orient (x 1) (x 0) (x 3) = -orient (x 0) (x 1) (x 3) by simp only [orient_def]; ring, sg_neg (hx 0 1 3 (by decide) (by decide) (by decide))]
  have r104 : sg (orient (x 1) (x 0) (x 4)) = !sg (orient (x 0) (x 1) (x 4)) := by
    rw [show orient (x 1) (x 0) (x 4) = -orient (x 0) (x 1) (x 4) by simp only [orient_def]; ring, sg_neg (hx 0 1 4 (by decide) (by decide) (by decide))]
  have r120 : sg (orient (x 1) (x 2) (x 0)) = sg (orient (x 0) (x 1) (x 2)) := by
    rw [show orient (x 1) (x 2) (x 0) = orient (x 0) (x 1) (x 2) by simp only [orient_def]; ring]
  have r130 : sg (orient (x 1) (x 3) (x 0)) = sg (orient (x 0) (x 1) (x 3)) := by
    rw [show orient (x 1) (x 3) (x 0) = orient (x 0) (x 1) (x 3) by simp only [orient_def]; ring]
  have r132 : sg (orient (x 1) (x 3) (x 2)) = !sg (orient (x 1) (x 2) (x 3)) := by
    rw [show orient (x 1) (x 3) (x 2) = -orient (x 1) (x 2) (x 3) by simp only [orient_def]; ring, sg_neg (hx 1 2 3 (by decide) (by decide) (by decide))]
  have r140 : sg (orient (x 1) (x 4) (x 0)) = sg (orient (x 0) (x 1) (x 4)) := by
    rw [show orient (x 1) (x 4) (x 0) = orient (x 0) (x 1) (x 4) by simp only [orient_def]; ring]
  have r142 : sg (orient (x 1) (x 4) (x 2)) = !sg (orient (x 1) (x 2) (x 4)) := by
    rw [show orient (x 1) (x 4) (x 2) = -orient (x 1) (x 2) (x 4) by simp only [orient_def]; ring, sg_neg (hx 1 2 4 (by decide) (by decide) (by decide))]
  have r143 : sg (orient (x 1) (x 4) (x 3)) = !sg (orient (x 1) (x 3) (x 4)) := by
    rw [show orient (x 1) (x 4) (x 3) = -orient (x 1) (x 3) (x 4) by simp only [orient_def]; ring, sg_neg (hx 1 3 4 (by decide) (by decide) (by decide))]
  have r201 : sg (orient (x 2) (x 0) (x 1)) = sg (orient (x 0) (x 1) (x 2)) := by
    rw [show orient (x 2) (x 0) (x 1) = orient (x 0) (x 1) (x 2) by simp only [orient_def]; ring]
  have r203 : sg (orient (x 2) (x 0) (x 3)) = !sg (orient (x 0) (x 2) (x 3)) := by
    rw [show orient (x 2) (x 0) (x 3) = -orient (x 0) (x 2) (x 3) by simp only [orient_def]; ring, sg_neg (hx 0 2 3 (by decide) (by decide) (by decide))]
  have r204 : sg (orient (x 2) (x 0) (x 4)) = !sg (orient (x 0) (x 2) (x 4)) := by
    rw [show orient (x 2) (x 0) (x 4) = -orient (x 0) (x 2) (x 4) by simp only [orient_def]; ring, sg_neg (hx 0 2 4 (by decide) (by decide) (by decide))]
  have r213 : sg (orient (x 2) (x 1) (x 3)) = !sg (orient (x 1) (x 2) (x 3)) := by
    rw [show orient (x 2) (x 1) (x 3) = -orient (x 1) (x 2) (x 3) by simp only [orient_def]; ring, sg_neg (hx 1 2 3 (by decide) (by decide) (by decide))]
  have r214 : sg (orient (x 2) (x 1) (x 4)) = !sg (orient (x 1) (x 2) (x 4)) := by
    rw [show orient (x 2) (x 1) (x 4) = -orient (x 1) (x 2) (x 4) by simp only [orient_def]; ring, sg_neg (hx 1 2 4 (by decide) (by decide) (by decide))]
  have r230 : sg (orient (x 2) (x 3) (x 0)) = sg (orient (x 0) (x 2) (x 3)) := by
    rw [show orient (x 2) (x 3) (x 0) = orient (x 0) (x 2) (x 3) by simp only [orient_def]; ring]
  have r231 : sg (orient (x 2) (x 3) (x 1)) = sg (orient (x 1) (x 2) (x 3)) := by
    rw [show orient (x 2) (x 3) (x 1) = orient (x 1) (x 2) (x 3) by simp only [orient_def]; ring]
  have r240 : sg (orient (x 2) (x 4) (x 0)) = sg (orient (x 0) (x 2) (x 4)) := by
    rw [show orient (x 2) (x 4) (x 0) = orient (x 0) (x 2) (x 4) by simp only [orient_def]; ring]
  have r241 : sg (orient (x 2) (x 4) (x 1)) = sg (orient (x 1) (x 2) (x 4)) := by
    rw [show orient (x 2) (x 4) (x 1) = orient (x 1) (x 2) (x 4) by simp only [orient_def]; ring]
  have r243 : sg (orient (x 2) (x 4) (x 3)) = !sg (orient (x 2) (x 3) (x 4)) := by
    rw [show orient (x 2) (x 4) (x 3) = -orient (x 2) (x 3) (x 4) by simp only [orient_def]; ring, sg_neg (hx 2 3 4 (by decide) (by decide) (by decide))]
  have r301 : sg (orient (x 3) (x 0) (x 1)) = sg (orient (x 0) (x 1) (x 3)) := by
    rw [show orient (x 3) (x 0) (x 1) = orient (x 0) (x 1) (x 3) by simp only [orient_def]; ring]
  have r302 : sg (orient (x 3) (x 0) (x 2)) = sg (orient (x 0) (x 2) (x 3)) := by
    rw [show orient (x 3) (x 0) (x 2) = orient (x 0) (x 2) (x 3) by simp only [orient_def]; ring]
  have r304 : sg (orient (x 3) (x 0) (x 4)) = !sg (orient (x 0) (x 3) (x 4)) := by
    rw [show orient (x 3) (x 0) (x 4) = -orient (x 0) (x 3) (x 4) by simp only [orient_def]; ring, sg_neg (hx 0 3 4 (by decide) (by decide) (by decide))]
  have r312 : sg (orient (x 3) (x 1) (x 2)) = sg (orient (x 1) (x 2) (x 3)) := by
    rw [show orient (x 3) (x 1) (x 2) = orient (x 1) (x 2) (x 3) by simp only [orient_def]; ring]
  have r314 : sg (orient (x 3) (x 1) (x 4)) = !sg (orient (x 1) (x 3) (x 4)) := by
    rw [show orient (x 3) (x 1) (x 4) = -orient (x 1) (x 3) (x 4) by simp only [orient_def]; ring, sg_neg (hx 1 3 4 (by decide) (by decide) (by decide))]
  have r324 : sg (orient (x 3) (x 2) (x 4)) = !sg (orient (x 2) (x 3) (x 4)) := by
    rw [show orient (x 3) (x 2) (x 4) = -orient (x 2) (x 3) (x 4) by simp only [orient_def]; ring, sg_neg (hx 2 3 4 (by decide) (by decide) (by decide))]
  have r340 : sg (orient (x 3) (x 4) (x 0)) = sg (orient (x 0) (x 3) (x 4)) := by
    rw [show orient (x 3) (x 4) (x 0) = orient (x 0) (x 3) (x 4) by simp only [orient_def]; ring]
  have r341 : sg (orient (x 3) (x 4) (x 1)) = sg (orient (x 1) (x 3) (x 4)) := by
    rw [show orient (x 3) (x 4) (x 1) = orient (x 1) (x 3) (x 4) by simp only [orient_def]; ring]
  have r342 : sg (orient (x 3) (x 4) (x 2)) = sg (orient (x 2) (x 3) (x 4)) := by
    rw [show orient (x 3) (x 4) (x 2) = orient (x 2) (x 3) (x 4) by simp only [orient_def]; ring]
  have r401 : sg (orient (x 4) (x 0) (x 1)) = sg (orient (x 0) (x 1) (x 4)) := by
    rw [show orient (x 4) (x 0) (x 1) = orient (x 0) (x 1) (x 4) by simp only [orient_def]; ring]
  have r402 : sg (orient (x 4) (x 0) (x 2)) = sg (orient (x 0) (x 2) (x 4)) := by
    rw [show orient (x 4) (x 0) (x 2) = orient (x 0) (x 2) (x 4) by simp only [orient_def]; ring]
  have r403 : sg (orient (x 4) (x 0) (x 3)) = sg (orient (x 0) (x 3) (x 4)) := by
    rw [show orient (x 4) (x 0) (x 3) = orient (x 0) (x 3) (x 4) by simp only [orient_def]; ring]
  have r412 : sg (orient (x 4) (x 1) (x 2)) = sg (orient (x 1) (x 2) (x 4)) := by
    rw [show orient (x 4) (x 1) (x 2) = orient (x 1) (x 2) (x 4) by simp only [orient_def]; ring]
  have r413 : sg (orient (x 4) (x 1) (x 3)) = sg (orient (x 1) (x 3) (x 4)) := by
    rw [show orient (x 4) (x 1) (x 3) = orient (x 1) (x 3) (x 4) by simp only [orient_def]; ring]
  have r423 : sg (orient (x 4) (x 2) (x 3)) = sg (orient (x 2) (x 3) (x 4)) := by
    rw [show orient (x 4) (x 2) (x 3) = orient (x 2) (x 3) (x 4) by simp only [orient_def]; ring]
  have g0 := gp_of (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0 1 2 (by decide) (by decide) (by decide)) (hx 0 3 4 (by decide) (by decide) (by decide)) (hx 0 1 3 (by decide) (by decide) (by decide))
    (hx 0 2 4 (by decide) (by decide) (by decide)) (hx 0 1 4 (by decide) (by decide) (by decide)) (hx 0 2 3 (by decide) (by decide) (by decide))
  have g1 := gp_of (x 1) (x 0) (x 2) (x 3) (x 4) (hx 1 0 2 (by decide) (by decide) (by decide)) (hx 1 3 4 (by decide) (by decide) (by decide)) (hx 1 0 3 (by decide) (by decide) (by decide))
    (hx 1 2 4 (by decide) (by decide) (by decide)) (hx 1 0 4 (by decide) (by decide) (by decide)) (hx 1 2 3 (by decide) (by decide) (by decide))
  rw [r102, r103, r104] at g1
  have g2 := gp_of (x 2) (x 0) (x 1) (x 3) (x 4) (hx 2 0 1 (by decide) (by decide) (by decide)) (hx 2 3 4 (by decide) (by decide) (by decide)) (hx 2 0 3 (by decide) (by decide) (by decide))
    (hx 2 1 4 (by decide) (by decide) (by decide)) (hx 2 0 4 (by decide) (by decide) (by decide)) (hx 2 1 3 (by decide) (by decide) (by decide))
  rw [r201, r203, r214, r204, r213] at g2
  have g3 := gp_of (x 3) (x 0) (x 1) (x 2) (x 4) (hx 3 0 1 (by decide) (by decide) (by decide)) (hx 3 2 4 (by decide) (by decide) (by decide)) (hx 3 0 2 (by decide) (by decide) (by decide))
    (hx 3 1 4 (by decide) (by decide) (by decide)) (hx 3 0 4 (by decide) (by decide) (by decide)) (hx 3 1 2 (by decide) (by decide) (by decide))
  rw [r301, r324, r302, r314, r304, r312] at g3
  have g4 := gp_of (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4 0 1 (by decide) (by decide) (by decide)) (hx 4 2 3 (by decide) (by decide) (by decide)) (hx 4 0 2 (by decide) (by decide) (by decide))
    (hx 4 1 3 (by decide) (by decide) (by decide)) (hx 4 0 3 (by decide) (by decide) (by decide)) (hx 4 1 2 (by decide) (by decide) (by decide))
  rw [r401, r423, r402, r413, r403, r412] at g4
  have key := klein_bool (sg (orient (x 0) (x 1) (x 2))) (sg (orient (x 0) (x 1) (x 3))) (sg (orient (x 0) (x 1) (x 4))) (sg (orient (x 0) (x 2) (x 3))) (sg (orient (x 0) (x 2) (x 4))) (sg (orient (x 0) (x 3) (x 4))) (sg (orient (x 1) (x 2) (x 3))) (sg (orient (x 1) (x 2) (x 4))) (sg (orient (x 1) (x 3) (x 4))) (sg (orient (x 2) (x 3) (x 4))) g0 g1 g2 g3 g4
  have c0 := cross_of (x 0) (x 1) (x 2) (x 3) (hx 0 1 2 (by decide) (by decide) (by decide)) (hx 0 1 3 (by decide) (by decide) (by decide)) (hx 2 3 0 (by decide) (by decide) (by decide)) (hx 2 3 1 (by decide) (by decide) (by decide))
  rw [r230, r231] at c0
  have c1 := cross_of (x 0) (x 1) (x 2) (x 4) (hx 0 1 2 (by decide) (by decide) (by decide)) (hx 0 1 4 (by decide) (by decide) (by decide)) (hx 2 4 0 (by decide) (by decide) (by decide)) (hx 2 4 1 (by decide) (by decide) (by decide))
  rw [r240, r241] at c1
  have c2 := cross_of (x 0) (x 1) (x 3) (x 4) (hx 0 1 3 (by decide) (by decide) (by decide)) (hx 0 1 4 (by decide) (by decide) (by decide)) (hx 3 4 0 (by decide) (by decide) (by decide)) (hx 3 4 1 (by decide) (by decide) (by decide))
  rw [r340, r341] at c2
  have c3 := cross_of (x 0) (x 2) (x 1) (x 3) (hx 0 2 1 (by decide) (by decide) (by decide)) (hx 0 2 3 (by decide) (by decide) (by decide)) (hx 1 3 0 (by decide) (by decide) (by decide)) (hx 1 3 2 (by decide) (by decide) (by decide))
  rw [r021, r130, r132] at c3
  have c4 := cross_of (x 0) (x 2) (x 1) (x 4) (hx 0 2 1 (by decide) (by decide) (by decide)) (hx 0 2 4 (by decide) (by decide) (by decide)) (hx 1 4 0 (by decide) (by decide) (by decide)) (hx 1 4 2 (by decide) (by decide) (by decide))
  rw [r021, r140, r142] at c4
  have c5 := cross_of (x 0) (x 2) (x 3) (x 4) (hx 0 2 3 (by decide) (by decide) (by decide)) (hx 0 2 4 (by decide) (by decide) (by decide)) (hx 3 4 0 (by decide) (by decide) (by decide)) (hx 3 4 2 (by decide) (by decide) (by decide))
  rw [r340, r342] at c5
  have c6 := cross_of (x 0) (x 3) (x 1) (x 2) (hx 0 3 1 (by decide) (by decide) (by decide)) (hx 0 3 2 (by decide) (by decide) (by decide)) (hx 1 2 0 (by decide) (by decide) (by decide)) (hx 1 2 3 (by decide) (by decide) (by decide))
  rw [r031, r032, r120] at c6
  have c7 := cross_of (x 0) (x 3) (x 1) (x 4) (hx 0 3 1 (by decide) (by decide) (by decide)) (hx 0 3 4 (by decide) (by decide) (by decide)) (hx 1 4 0 (by decide) (by decide) (by decide)) (hx 1 4 3 (by decide) (by decide) (by decide))
  rw [r031, r140, r143] at c7
  have c8 := cross_of (x 0) (x 3) (x 2) (x 4) (hx 0 3 2 (by decide) (by decide) (by decide)) (hx 0 3 4 (by decide) (by decide) (by decide)) (hx 2 4 0 (by decide) (by decide) (by decide)) (hx 2 4 3 (by decide) (by decide) (by decide))
  rw [r032, r240, r243] at c8
  have c9 := cross_of (x 0) (x 4) (x 1) (x 2) (hx 0 4 1 (by decide) (by decide) (by decide)) (hx 0 4 2 (by decide) (by decide) (by decide)) (hx 1 2 0 (by decide) (by decide) (by decide)) (hx 1 2 4 (by decide) (by decide) (by decide))
  rw [r041, r042, r120] at c9
  have c10 := cross_of (x 0) (x 4) (x 1) (x 3) (hx 0 4 1 (by decide) (by decide) (by decide)) (hx 0 4 3 (by decide) (by decide) (by decide)) (hx 1 3 0 (by decide) (by decide) (by decide)) (hx 1 3 4 (by decide) (by decide) (by decide))
  rw [r041, r043, r130] at c10
  have c11 := cross_of (x 0) (x 4) (x 2) (x 3) (hx 0 4 2 (by decide) (by decide) (by decide)) (hx 0 4 3 (by decide) (by decide) (by decide)) (hx 2 3 0 (by decide) (by decide) (by decide)) (hx 2 3 4 (by decide) (by decide) (by decide))
  rw [r042, r043, r230] at c11
  have c12 := cross_of (x 1) (x 2) (x 3) (x 4) (hx 1 2 3 (by decide) (by decide) (by decide)) (hx 1 2 4 (by decide) (by decide) (by decide)) (hx 3 4 1 (by decide) (by decide) (by decide)) (hx 3 4 2 (by decide) (by decide) (by decide))
  rw [r341, r342] at c12
  have c13 := cross_of (x 1) (x 3) (x 2) (x 4) (hx 1 3 2 (by decide) (by decide) (by decide)) (hx 1 3 4 (by decide) (by decide) (by decide)) (hx 2 4 1 (by decide) (by decide) (by decide)) (hx 2 4 3 (by decide) (by decide) (by decide))
  rw [r132, r241, r243] at c13
  have c14 := cross_of (x 1) (x 4) (x 2) (x 3) (hx 1 4 2 (by decide) (by decide) (by decide)) (hx 1 4 3 (by decide) (by decide) (by decide)) (hx 2 3 1 (by decide) (by decide) (by decide)) (hx 2 3 4 (by decide) (by decide) (by decide))
  rw [r142, r143, r231] at c14
  simp only [Bool.or_eq_true] at key
  rcases key with h | key
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, c0 h⟩
  rcases key with h | key
  · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, c1 h⟩
  rcases key with h | key
  · exact ⟨0, 1, 3, 4, by decide, by decide, by decide, by decide, by decide, c2 h⟩
  rcases key with h | key
  · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, c3 h⟩
  rcases key with h | key
  · exact ⟨0, 2, 1, 4, by decide, by decide, by decide, by decide, by decide, c4 h⟩
  rcases key with h | key
  · exact ⟨0, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, c5 h⟩
  rcases key with h | key
  · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, c6 h⟩
  rcases key with h | key
  · exact ⟨0, 3, 1, 4, by decide, by decide, by decide, by decide, by decide, c7 h⟩
  rcases key with h | key
  · exact ⟨0, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, c8 h⟩
  rcases key with h | key
  · exact ⟨0, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, c9 h⟩
  rcases key with h | key
  · exact ⟨0, 4, 1, 3, by decide, by decide, by decide, by decide, by decide, c10 h⟩
  rcases key with h | key
  · exact ⟨0, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, c11 h⟩
  rcases key with h | key
  · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, c12 h⟩
  rcases key with h | key
  · exact ⟨1, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, c13 h⟩
  exact ⟨1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, c14 key⟩

/-- The pairs of crossing edges of the drawing, each listed once as
`(a, b, c, d)` with `a < b`, `c < d`, `a < c`, the edges sharing no vertex. -/
noncomputable def crossingPairs {n : ℕ} (x : Fin n → Point2D) :
    Finset (Fin n × Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun q => q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 < q.2.2.1 ∧
    q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ Intersects (seg (x q.1) (x q.2.1)) (seg (x q.2.2.1) (x q.2.2.2))

/-- The number of crossings. -/
noncomputable def crossings {n : ℕ} (x : Fin n → Point2D) : ℕ := (crossingPairs x).card

theorem mem_crossingPairs {n : ℕ} {x : Fin n → Point2D} {q : Fin n × Fin n × Fin n × Fin n} :
    q ∈ crossingPairs x ↔ q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 < q.2.2.1 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
        Intersects (seg (x q.1) (x q.2.1)) (seg (x q.2.2.1) (x q.2.2.2)) := by
  classical
  simp [crossingPairs]

/-- `cr̄(K₅) ≥ 1`. -/
theorem crossings_ge_one (x : Fin 5 → Point2D) (hx : NoThreeCollinear x) : 1 ≤ crossings x := by
  obtain ⟨a, b, c, d, h⟩ := klein x hx
  exact Finset.card_pos.mpr ⟨(a, b, c, d), mem_crossingPairs.mpr h⟩

/-- Leaving out one of six points leaves a crossing pair among the other five. -/
theorem cross_avoiding (x : Fin 6 → Point2D) (hx : NoThreeCollinear x) (v : Fin 6) :
    ∃ q ∈ crossingPairs x, q.1 ≠ v ∧ q.2.1 ≠ v ∧ q.2.2.1 ≠ v ∧ q.2.2.2 ≠ v := by
  let e : Fin 5 → Fin 6 := v.succAbove
  have he : StrictMono e := Fin.strictMono_succAbove v
  have hx' : NoThreeCollinear (x ∘ e) := fun i j k hij hik hjk =>
    hx (e i) (e j) (e k) (he.injective.ne hij) (he.injective.ne hik) (he.injective.ne hjk)
  obtain ⟨a, b, c, d, hab, hcd, hac, hbc, hbd, hI⟩ := klein (x ∘ e) hx'
  exact ⟨(e a, e b, e c, e d), mem_crossingPairs.mpr ⟨he hab, he hcd, he hac,
    he.injective.ne hbc, he.injective.ne hbd, hI⟩, Fin.succAbove_ne v a, Fin.succAbove_ne v b,
    Fin.succAbove_ne v c, Fin.succAbove_ne v d⟩

theorem card_avoid_le : ∀ a b c d : Fin 6, a < b → c < d → a < c → b ≠ c → b ≠ d →
    (Finset.univ.filter (fun v : Fin 6 => v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d)).card ≤ 2 := by
  decide

/-- `cr̄(K₆) ≥ 3`: each crossing pair, with four distinct ends, is found
avoiding at most two of the six points. -/
theorem crossings_six_ge_three (x : Fin 6 → Point2D) (hx : NoThreeCollinear x) :
    3 ≤ crossings x := by
  choose f hf using cross_avoiding x hx
  have hsub : Finset.univ.image f ⊆ crossingPairs x := by
    intro q hq
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq
    exact (hf v).1
  have hcard : (Finset.univ : Finset (Fin 6)).card ≤ 2 * (Finset.univ.image f).card := by
    apply Finset.card_le_mul_card_image
    intro q hq
    obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_crossingPairs.mp (hf v₀).1
    refine (Finset.card_le_card ?_).trans (card_avoid_le _ _ _ _ h1 h2 h3 h4 h5)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨-, a, b, c, d⟩ := hf v
    rw [hv] at a b c d
    exact ⟨a.symm, b.symm, c.symm, d.symm⟩
  have := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  unfold crossings
  omega

/-! ## Crossings are convex quadruples -/

/-- The increasing quadruples of indices whose points are in convex position. -/
noncomputable def convexQuads {n : ℕ} (x : Fin n → Point2D) :
    Finset (Fin n × Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    ConvexPosition4 (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2)

theorem mem_convexQuads {n : ℕ} {x : Fin n → Point2D} {q : Fin n × Fin n × Fin n × Fin n} :
    q ∈ convexQuads x ↔ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      ConvexPosition4 (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2) := by
  classical
  simp [convexQuads]

/-- The four ends of a crossing pair, in increasing order. -/
def sortQuad {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n × Fin n :=
  if q.2.1 < q.2.2.1 then q
  else if q.2.1 < q.2.2.2 then (q.1, q.2.2.1, q.2.1, q.2.2.2) else (q.1, q.2.2.1, q.2.2.2, q.2.1)

/-- The crossing pairing of an increasing quadruple. -/
noncomputable def pairOf {n : ℕ} (x : Fin n → Point2D) (q : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n := by
  classical
  exact if Intersects (seg (x q.1) (x q.2.1)) (seg (x q.2.2.1) (x q.2.2.2)) then q
    else if Intersects (seg (x q.1) (x q.2.2.1)) (seg (x q.2.1) (x q.2.2.2))
      then (q.1, q.2.2.1, q.2.1, q.2.2.2) else (q.1, q.2.2.2, q.2.1, q.2.2.1)

/-- `convexPosition4_iff` for an increasing quadruple of a configuration in
general position. -/
theorem quad_iff {n : ℕ} {x : Fin n → Point2D} (hx : NoThreeCollinear x) {w a b c : Fin n}
    (h₁ : w < a) (h₂ : a < b) (h₃ : b < c) :
    (ConvexPosition4 (x w) (x a) (x b) (x c) ↔ Intersects (seg (x w) (x a)) (seg (x b) (x c)) ∨
        Intersects (seg (x w) (x b)) (seg (x a) (x c)) ∨
        Intersects (seg (x w) (x c)) (seg (x a) (x b))) ∧
      ¬ (Intersects (seg (x w) (x a)) (seg (x b) (x c)) ∧
        Intersects (seg (x w) (x b)) (seg (x a) (x c))) ∧
      ¬ (Intersects (seg (x w) (x a)) (seg (x b) (x c)) ∧
        Intersects (seg (x w) (x c)) (seg (x a) (x b))) ∧
      ¬ (Intersects (seg (x w) (x b)) (seg (x a) (x c)) ∧
        Intersects (seg (x w) (x c)) (seg (x a) (x b))) :=
  convexPosition4_iff (hx w a b h₁.ne (h₁.trans h₂).ne h₂.ne)
    (hx w a c h₁.ne (h₁.trans (h₂.trans h₃)).ne (h₂.trans h₃).ne)
    (hx w b c (h₁.trans h₂).ne (h₁.trans (h₂.trans h₃)).ne h₃.ne)
    (hx a b c h₂.ne (h₂.trans h₃).ne h₃.ne)

/-- **Crossings count convex quadruples.** In general position the number of
crossing pairs of edges of the straight-line drawing of `Kₙ` is the number of
4-point subconfigurations in convex position. -/
theorem crossings_eq_card_convexQuads {n : ℕ} {x : Fin n → Point2D} (hx : NoThreeCollinear x) :
    crossings x = (convexQuads x).card := by
  classical
  refine Finset.card_bij' (fun t _ => sortQuad t) (fun q _ => pairOf x q) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ ht
    obtain ⟨hab, hcd, hac, hbc, hbd, hI⟩ := mem_crossingPairs.mp ht
    simp only at hab hcd hac hbc hbd hI
    rw [mem_convexQuads]
    unfold sortQuad
    simp only
    split_ifs with h1 h2
    · exact ⟨hab, h1, hcd, ((quad_iff hx hab h1 hcd).1).mpr (Or.inl hI)⟩
    · have h1' : c < b := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hbc)
      exact ⟨hac, h1', h2, ((quad_iff hx hac h1' h2).1).mpr (Or.inr (Or.inl hI))⟩
    · have h2' : d < b := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbd)
      exact ⟨hac, hcd, h2', ((quad_iff hx hac hcd h2').1).mpr (Or.inr (Or.inr hI))⟩
  · rintro ⟨w, a, b, c⟩ hq
    obtain ⟨h1, h2, h3, hcv⟩ := mem_convexQuads.mp hq
    simp only at h1 h2 h3 hcv
    have hI := ((quad_iff hx h1 h2 h3).1).mp hcv
    rw [mem_crossingPairs]
    unfold pairOf
    simp only
    split_ifs with k1 k2
    · exact ⟨h1, h3, h1.trans h2, h2.ne, (h2.trans h3).ne, k1⟩
    · exact ⟨h1.trans h2, h3.trans' h2, h1, h2.ne', h3.ne, k2⟩
    · refine ⟨h1.trans (h2.trans h3), h2, h1, (h2.trans h3).ne', h3.ne', ?_⟩
      rcases hI with h | h | h
      · exact absurd h k1
      · exact absurd h k2
      · exact h
  · rintro ⟨a, b, c, d⟩ ht
    obtain ⟨hab, hcd, hac, hbc, hbd, hI⟩ := mem_crossingPairs.mp ht
    simp only at hab hcd hac hbc hbd hI
    by_cases h1 : b < c
    · simp [sortQuad, h1, pairOf, hI]
    · have h1' : c < b := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hbc)
      by_cases h2 : b < d
      · obtain ⟨-, n12, -, -⟩ := quad_iff hx hac h1' h2
        have k1 : ¬ Intersects (seg (x a) (x c)) (seg (x b) (x d)) := fun k => n12 ⟨k, hI⟩
        simp [sortQuad, h1, h2, pairOf, k1, hI]
      · have h2' : d < b := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbd)
        obtain ⟨-, -, n13, n23⟩ := quad_iff hx hac hcd h2'
        have k1 : ¬ Intersects (seg (x a) (x c)) (seg (x d) (x b)) := fun k => n13 ⟨k, hI⟩
        have k2 : ¬ Intersects (seg (x a) (x d)) (seg (x c) (x b)) := fun k => n23 ⟨k, hI⟩
        simp [sortQuad, h1, h2, pairOf, k1, k2]
  · rintro ⟨w, a, b, c⟩ hq
    obtain ⟨h1, h2, h3, -⟩ := mem_convexQuads.mp hq
    simp only at h1 h2 h3
    unfold pairOf
    split_ifs with k1 k2
    · simp [sortQuad, h2]
    · simp [sortQuad, not_lt.mpr h2.le, h3]
    · simp [sortQuad, not_lt.mpr (h2.trans h3).le, not_lt.mpr h3.le]

/-! ## Double counting over subconfigurations -/

/-- The crossing pairs avoiding the index `v`. -/
noncomputable def avoiding {n : ℕ} (x : Fin n → Point2D) (v : Fin n) :
    Finset (Fin n × Fin n × Fin n × Fin n) := by
  classical
  exact (crossingPairs x).filter fun q => q.1 ≠ v ∧ q.2.1 ≠ v ∧ q.2.2.1 ≠ v ∧ q.2.2.2 ≠ v

/-- Leaving out `v`, the crossings are the crossing pairs avoiding `v`. -/
theorem crossings_succAbove {n : ℕ} (x : Fin (n + 1) → Point2D) (v : Fin (n + 1)) :
    crossings (x ∘ v.succAbove) = (avoiding x v).card := by
  classical
  have he : StrictMono v.succAbove := Fin.strictMono_succAbove v
  unfold crossings
  refine Finset.card_bij (fun q _ => (v.succAbove q.1, v.succAbove q.2.1, v.succAbove q.2.2.1,
    v.succAbove q.2.2.2)) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨h1, h2, h3, h4, h5, hI⟩ := mem_crossingPairs.mp hq
    simp only [avoiding, Finset.mem_filter, mem_crossingPairs]
    exact ⟨⟨he h1, he h2, he h3, he.injective.ne h4, he.injective.ne h5, hI⟩,
      Fin.succAbove_ne v a, Fin.succAbove_ne v b, Fin.succAbove_ne v c, Fin.succAbove_ne v d⟩
  · rintro ⟨a, b, c, d⟩ - ⟨a', b', c', d'⟩ - h
    simp only [Prod.mk.injEq] at h
    simp [he.injective h.1, he.injective h.2.1, he.injective h.2.2.1, he.injective h.2.2.2]
  · rintro ⟨a, b, c, d⟩ hq
    simp only [avoiding, Finset.mem_filter, mem_crossingPairs] at hq
    obtain ⟨⟨h1, h2, h3, h4, h5, hI⟩, ha, hb, hc, hd⟩ := hq
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hd
    exact ⟨(a', b', c', d'), mem_crossingPairs.mpr ⟨he.lt_iff_lt.mp h1, he.lt_iff_lt.mp h2,
      he.lt_iff_lt.mp h3, fun h => h4 (congrArg _ h), fun h => h5 (congrArg _ h), hI⟩, rfl⟩

/-- Four distinct indices leave `n - 4` others. -/
theorem card_avoid {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d) (hac : a < c)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    (Finset.univ.filter fun v : Fin n => a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v).card = n - 4 := by
  classical
  have : (Finset.univ.filter fun v : Fin n => a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v) =
      Finset.univ \ {a, b, c, d} := by
    ext v; simp [eq_comm, not_or]
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have had : a ≠ d := (hac.trans hcd).ne
  rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_insert_of_notMem (by simp [hcd.ne]),
    Finset.card_singleton]

/-- **Double counting.** Summed over the `n + 1` ways to leave out a point, the
crossings of the subconfigurations count each crossing `n - 3` times. -/
theorem sum_crossings_succAbove {n : ℕ} (x : Fin (n + 1) → Point2D) :
    ∑ v : Fin (n + 1), crossings (x ∘ v.succAbove) = (n + 1 - 4) * crossings x := by
  classical
  simp_rw [crossings_succAbove, avoiding, Finset.card_filter]
  rw [Finset.sum_comm]
  unfold crossings
  rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_crossingPairs.mp hq
  rw [← Finset.card_filter]
  convert card_avoid h1 h2 h3 h4 h5 using 2

/-- **From `n` points to `n + 1`.** If every drawing on `n` points in general
position has at least `c` crossings, every drawing on `n + 1` points has at
least `(n + 1) c / (n - 3)`: `(n + 1) c ≤ (n - 3) cr̄`. -/
theorem crossings_lower_succ {n c : ℕ}
    (h : ∀ y : Fin n → Point2D, NoThreeCollinear y → c ≤ crossings y)
    (x : Fin (n + 1) → Point2D) (hx : NoThreeCollinear x) :
    (n + 1) * c ≤ (n + 1 - 4) * crossings x := by
  rw [← sum_crossings_succAbove]
  calc (n + 1) * c = ∑ _v : Fin (n + 1), c := by simp
    _ ≤ ∑ v : Fin (n + 1), crossings (x ∘ v.succAbove) := Finset.sum_le_sum fun v _ => h _ fun i j k hij hik hjk =>
        hx _ _ _ ((Fin.succAbove_right_injective).ne hij) ((Fin.succAbove_right_injective).ne hik)
          ((Fin.succAbove_right_injective).ne hjk)

/-- `cr̄(K₇) ≥ 7`, from `cr̄(K₆) ≥ 3` by double counting. The true value is 9:
averaging alone does not reach it. -/
theorem crossings_seven_ge_seven (x : Fin 7 → Point2D) (hx : NoThreeCollinear x) :
    7 ≤ crossings x := by
  have := crossings_lower_succ (n := 6) (c := 3) crossings_six_ge_three x hx
  omega

/-! ## Counting the crossings of an integer drawing exactly -/

/-- Segments `ab`, `cd` separate each other, by integer orientations. -/
def crossI (a b c d : IPoint) : Bool :=
  decide (orientI a b c * orientI a b d < 0 ∧ orientI c d a * orientI c d b < 0)

/-- The increasing quadruple `q` has a crossing pairing, by integer orientations. -/
def convexB {n : ℕ} (z : Fin n → IPoint) (q : Fin n × Fin n × Fin n × Fin n) : Bool :=
  crossI (z q.1) (z q.2.1) (z q.2.2.1) (z q.2.2.2) ||
    crossI (z q.1) (z q.2.2.1) (z q.2.1) (z q.2.2.2) ||
    crossI (z q.1) (z q.2.2.2) (z q.2.1) (z q.2.2.1)

/-- The crossings of an integer drawing, counted as convex quadruples. -/
def countI {n : ℕ} (z : Fin n → IPoint) : ℕ :=
  (Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ convexB z q = true).card

/-- No three points of an integer drawing on a line, as a computation. -/
def gpI {n : ℕ} (z : Fin n → IPoint) : Bool :=
  decide (∀ i j k : Fin n, i < j → j < k → orientI (z i) (z j) (z k) ≠ 0)

theorem noThreeCollinear_of_gpI {n : ℕ} {z : Fin n → IPoint} (h : gpI z = true) :
    NoThreeCollinear (fun i => (z i).toPoint2D) := by
  simp only [gpI, decide_eq_true_eq] at h
  intro i j k hij hik hjk h0
  simp only [orient_toPoint2D, Int.cast_eq_zero] at h0
  have s12 : ∀ a b c : IPoint, orientI b a c = -orientI a b c := by
    intro a b c; simp only [orientI]; ring
  have s23 : ∀ a b c : IPoint, orientI a c b = -orientI a b c := by
    intro a b c; simp only [orientI]; ring
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
  · exact h i j k h1 h2 h0
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact h i k j h3 h2 (by rw [s23]; simp [h0])
  · exact h k i j h3 h1 (by rw [s12, s23]; simp [h0])
  · exact h j i k h1 h3 (by rw [s12]; simp [h0])
  · exact h j k i h2 h3 (by rw [s23, s12]; simp [h0])
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · exact h k j i h2 h1 (by rw [s12, s23, s12]; simp [h0])

/-- In general position, segment intersection of an integer drawing is the
integer sign test. -/
theorem intersects_iff_crossI {n : ℕ} {z : Fin n → IPoint}
    (hx : NoThreeCollinear (fun i => (z i).toPoint2D)) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Intersects (seg (z a).toPoint2D (z b).toPoint2D) (seg (z c).toPoint2D (z d).toPoint2D) ↔
      crossI (z a) (z b) (z c) (z d) = true := by
  rw [intersects_seg_iff (hx a b c hab hac hbc) (hx a b d hab had hbd) (hx c d a hcd hac.symm had.symm)
    (hx c d b hcd hbc.symm hbd.symm)]
  simp only [orient_toPoint2D, crossI, decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> first | exact_mod_cast h1 | exact_mod_cast h2

/-- **The verified counter.** In general position the crossings of an integer
drawing are `countI`. -/
theorem crossings_eq_countI {n : ℕ} {z : Fin n → IPoint} (h : gpI z = true) :
    crossings (fun i => (z i).toPoint2D) = countI z := by
  classical
  have hx := noThreeCollinear_of_gpI h
  rw [crossings_eq_card_convexQuads hx, convexQuads, countI]
  congr 1
  ext ⟨w, a, b, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, hcv⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases ((quad_iff hx h1 h2 h3).1).mp hcv with k | k | k
    · simp [convexB, (intersects_iff_crossI hx h1.ne (h1.trans h2).ne (h1.trans (h2.trans h3)).ne
        h2.ne (h2.trans h3).ne h3.ne).mp k]
    · simp [convexB, (intersects_iff_crossI hx (h1.trans h2).ne h1.ne (h1.trans (h2.trans h3)).ne
        h2.ne' h3.ne (h2.trans h3).ne).mp k]
    · simp [convexB, (intersects_iff_crossI hx (h1.trans (h2.trans h3)).ne h1.ne (h1.trans h2).ne
        (h2.trans h3).ne' h3.ne' h2.ne).mp k]
  · rintro ⟨h1, h2, h3, hb⟩
    refine ⟨h1, h2, h3, ((quad_iff hx h1 h2 h3).1).mpr ?_⟩
    simp only [convexB, Bool.or_eq_true] at hb
    rcases hb with (k | k) | k
    · exact Or.inl ((intersects_iff_crossI hx h1.ne (h1.trans h2).ne (h1.trans (h2.trans h3)).ne
        h2.ne (h2.trans h3).ne h3.ne).mpr k)
    · exact Or.inr (Or.inl ((intersects_iff_crossI hx (h1.trans h2).ne h1.ne
        (h1.trans (h2.trans h3)).ne h2.ne' h3.ne (h2.trans h3).ne).mpr k))
    · exact Or.inr (Or.inr ((intersects_iff_crossI hx (h1.trans (h2.trans h3)).ne h1.ne
        (h1.trans h2).ne (h2.trans h3).ne' h3.ne' h2.ne).mpr k))

/-- `cr̄(K₅) ≤ 1`: a triangle with two points inside. With `crossings_ge_one`,
`cr̄(K₅) = 1`. -/
theorem exists_five_le_one : ∃ x : Fin 5 → Point2D, NoThreeCollinear x ∧ crossings x ≤ 1 := by
  let z : Fin 5 → IPoint := ![⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 6⟩, ⟨2, 2⟩, ⟨4, 3⟩]
  have hgp : gpI z = true := by decide +kernel
  exact ⟨_, noThreeCollinear_of_gpI hgp, by rw [crossings_eq_countI hgp]; decide +kernel⟩

/-- `cr̄(K₆) ≤ 3`. With `crossings_six_ge_three`, `cr̄(K₆) = 3`. -/
theorem exists_six_le_three : ∃ x : Fin 6 → Point2D, NoThreeCollinear x ∧ crossings x ≤ 3 := by
  let z : Fin 6 → IPoint := ![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 11⟩, ⟨5, 3⟩, ⟨7, 3⟩, ⟨6, 6⟩]
  have hgp : gpI z = true := by decide +kernel
  exact ⟨_, noThreeCollinear_of_gpI hgp, by rw [crossings_eq_countI hgp]; decide +kernel⟩

/-- `cr̄(K₇) ≤ 9` (the known value; the lower bound proved here is only 7). -/
theorem exists_seven_le_nine : ∃ x : Fin 7 → Point2D, NoThreeCollinear x ∧ crossings x ≤ 9 := by
  let z : Fin 7 → IPoint := ![⟨12, 8⟩, ⟨12, 6⟩, ⟨20, 2⟩, ⟨7, 4⟩, ⟨14, 3⟩, ⟨16, 14⟩, ⟨5, 3⟩]
  have hgp : gpI z = true := by decide +kernel
  exact ⟨_, noThreeCollinear_of_gpI hgp, by rw [crossings_eq_countI hgp]; decide +kernel⟩

end ComputationalGeometry
