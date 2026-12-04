import LeanComputationalGeometry.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dot products, squared distances and projection

Distances are compared without square roots: `sqDist a b = (a.x - b.x)^2 + (a.y - b.y)^2` is
`dist a b ^ 2` (`dist_sq_eq_sqDist`), so `dist` comparisons are `sqDist` comparisons
(`dist_lt_dist_iff_sqDist`, `dist_le_dist_iff_sqDist`, `dist_eq_dist_iff_sqDist`), which are
polynomial and exact on integer coordinates (`sqDistI`, `sqDist_toPoint2D` in `ExactDistance.lean`).

`dot u w` is Mathlib's inner product on the plane (`inner_eq_dot`).

`projLine a b p` is the orthogonal projection of `p` onto the line through `a` and `b`
(`a ≠ b`). It lies on Mathlib's `line[ℝ, a, b]` (`projLine_mem_line`), the residual is
orthogonal to the line (`dot_sub_projLine`), and it is the closest point of the line
(`dist_projLine_le`); for `a = b` it is `a`, and no claim beyond that is made.
-/

namespace ComputationalGeometry

open Point2D

/-- The dot product of two vectors of the plane. -/
def dot (u w : Point2D) : ℝ := u.x * w.x + u.y * w.y

theorem inner_eq_dot (u w : Point2D) : inner ℝ u w = dot u w := by
  simp only [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial, Point2D.x, Point2D.y]
  ring

theorem dot_comm (u w : Point2D) : dot u w = dot w u := by unfold dot; ring

theorem dot_self_nonneg (u : Point2D) : 0 ≤ dot u u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem dot_self_eq_zero (u : Point2D) : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold dot at h
    have hx : u.x = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
    have hy : u.y = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
    exact Point2D.ext hx hy
  · rintro rfl; simp [dot]

/-- The squared distance between two points. -/
def sqDist (a b : Point2D) : ℝ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2

theorem sqDist_eq_dot (a b : Point2D) : sqDist a b = dot (a - b) (a - b) := by
  simp only [sqDist, dot, x_sub, y_sub]; ring

/-- The polarization identity expressing a dot product through three squared
distances. -/
theorem two_mul_dot_sub_sub (a b p : Point2D) :
    2 * dot (p - a) (b - a) = sqDist p a + sqDist b a - sqDist p b := by
  simp only [dot, sqDist, x_sub, y_sub]
  ring

/-- An orientation determinant is preserved up to the squared edge length
when points are expressed by their dot-product and signed-area coordinates
relative to a nondegenerate baseline. -/
theorem orient_mul_sqDist_eq_projected_det (a b p q r : Point2D) :
    orient p q r * sqDist b a =
      (dot (q - a) (b - a) - dot (p - a) (b - a)) *
        (orient a b r - orient a b p) -
      (orient a b q - orient a b p) *
        (dot (r - a) (b - a) - dot (p - a) (b - a)) := by
  simp only [orient, cross, dot, sqDist, x_sub, y_sub]
  ring

theorem sqDist_comm (a b : Point2D) : sqDist a b = sqDist b a := by unfold sqDist; ring

theorem sqDist_nonneg (a b : Point2D) : 0 ≤ sqDist a b := by unfold sqDist; positivity

@[simp] theorem sqDist_self (a : Point2D) : sqDist a a = 0 := by simp [sqDist]

theorem sqDist_eq_zero (a b : Point2D) : sqDist a b = 0 ↔ a = b := by
  rw [sqDist_eq_dot, dot_self_eq_zero, sub_eq_zero]

/-- The squared distance is the square of Mathlib's Euclidean distance. -/
theorem dist_sq_eq_sqDist (a b : Point2D) : dist a b ^ 2 = sqDist a b := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  rfl

theorem dist_eq_sqrt_sqDist (a b : Point2D) : dist a b = Real.sqrt (sqDist a b) := by
  rw [← dist_sq_eq_sqDist, Real.sqrt_sq dist_nonneg]

/-- Comparing distances is comparing squared distances. -/
theorem dist_lt_dist_iff_sqDist (a b c d : Point2D) :
    dist a b < dist c d ↔ sqDist a b < sqDist c d := by
  rw [← dist_sq_eq_sqDist, ← dist_sq_eq_sqDist]
  exact (pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).symm

theorem dist_le_dist_iff_sqDist (a b c d : Point2D) :
    dist a b ≤ dist c d ↔ sqDist a b ≤ sqDist c d := by
  rw [← dist_sq_eq_sqDist, ← dist_sq_eq_sqDist]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).symm

theorem dist_eq_dist_iff_sqDist (a b c d : Point2D) :
    dist a b = dist c d ↔ sqDist a b = sqDist c d := by
  rw [← dist_sq_eq_sqDist, ← dist_sq_eq_sqDist]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).symm

/-- If `p` is no farther from either endpoint than the endpoints are from one
another, and `p` is distinct from both endpoints, its projection coordinate
along `a-b` lies strictly between the endpoint coordinates. -/
theorem dot_sub_endpoint_strict_between {a b p : Point2D}
    (hap : p ≠ a) (hbp : p ≠ b)
    (hpa : dist p a ≤ dist a b) (hpb : dist p b ≤ dist a b) :
    0 < dot (p - a) (b - a) ∧ dot (p - a) (b - a) < sqDist b a := by
  have hpaSq : sqDist p a ≤ sqDist a b := (dist_le_dist_iff_sqDist p a a b).mp hpa
  have hpbSq : sqDist p b ≤ sqDist a b := (dist_le_dist_iff_sqDist p b a b).mp hpb
  have hsym : sqDist a b = sqDist b a := sqDist_comm a b
  have hpaPos : 0 < sqDist p a := by
    have hne : sqDist p a ≠ 0 := fun h => hap ((sqDist_eq_zero p a).mp h)
    exact lt_of_le_of_ne (sqDist_nonneg p a) (Ne.symm hne)
  have hpbPos : 0 < sqDist p b := by
    have hne : sqDist p b ≠ 0 := fun h => hbp ((sqDist_eq_zero p b).mp h)
    exact lt_of_le_of_ne (sqDist_nonneg p b) (Ne.symm hne)
  have hid := two_mul_dot_sub_sub a b p
  constructor <;> nlinarith [hid]

/-- Comparing a distance with a radius `r ≥ 0` is comparing the squared distance with `r ^ 2`. -/
theorem dist_lt_iff_sqDist {a b : Point2D} {r : ℝ} (hr : 0 ≤ r) :
    dist a b < r ↔ sqDist a b < r ^ 2 := by
  rw [← dist_sq_eq_sqDist]
  exact (pow_lt_pow_iff_left₀ dist_nonneg hr two_ne_zero).symm

/-! ## Projection onto a line -/

/-- The orthogonal projection of `p` onto the line through `a` and `b`; `a` when `a = b`. -/
noncomputable def projLine (a b p : Point2D) : Point2D :=
  a + (dot (p - a) (b - a) / sqDist b a) • (b - a)

theorem projLine_mem_line (a b p : Point2D) : projLine a b p ∈ line[ℝ, a, b] := by
  have h : projLine a b p = AffineMap.lineMap a b (dot (p - a) (b - a) / sqDist b a) := by
    rw [projLine, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [h]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The residual `p - projLine a b p` is orthogonal to the line. -/
theorem dot_sub_projLine {a b : Point2D} (hab : a ≠ b) (p : Point2D) :
    dot (p - projLine a b p) (b - a) = 0 := by
  have hd : sqDist b a ≠ 0 := fun h => hab ((sqDist_eq_zero b a).mp h).symm
  simp only [projLine, dot, sqDist, x_sub, y_sub, x_add, y_add, x_smul, y_smul] at hd ⊢
  field_simp
  ring

/-- Pythagoras on the line: for `q` on the line, `|p - q|² = |p - proj|² + |proj - q|²`. -/
theorem sqDist_eq_add_of_mem_line {a b : Point2D} (hab : a ≠ b) (p : Point2D) {q : Point2D}
    (hq : q ∈ line[ℝ, a, b]) :
    sqDist p q = sqDist p (projLine a b p) + sqDist (projLine a b p) q := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, AffineMap.lineMap a b t = q :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hd : sqDist b a ≠ 0 := fun h => hab ((sqDist_eq_zero b a).mp h).symm
  simp only [projLine, sqDist, dot, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, x_sub,
    y_sub, x_add, y_add, x_smul, y_smul] at hd ⊢
  field_simp
  ring

/-- The projection is the closest point of the line. -/
theorem dist_projLine_le {a b : Point2D} (hab : a ≠ b) (p : Point2D) {q : Point2D}
    (hq : q ∈ line[ℝ, a, b]) : dist p (projLine a b p) ≤ dist p q := by
  rw [dist_le_dist_iff_sqDist, sqDist_eq_add_of_mem_line hab p hq]
  linarith [sqDist_nonneg (projLine a b p) q]

end ComputationalGeometry
