import LeanComputationalGeometry.Distance
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Circumcircles and the InCircle predicate

The InCircle predicate of Delaunay triangulation is the sign of a 3×3 determinant,

```
inCircle a b c d = det | a.x - d.x   a.y - d.y   (a.x - d.x)² + (a.y - d.y)² |
                       | b.x - d.x   b.y - d.y   (b.x - d.x)² + (b.y - d.y)² |
                       | c.x - d.x   c.y - d.y   (c.x - d.x)² + (c.y - d.y)² |
```

(`inCircle`, a Mathlib `Matrix.det`). This file proves what that sign means.

* `circumcenter a b c` is given by a formula; for a nondegenerate triangle (`orient a b c ≠ 0`) it
  is equidistant from the three vertices (`sqDist_circumcenter_b`, `sqDist_circumcenter_c`) and
  it is the only such point (`eq_circumcenter`). So there is exactly one circle through `a`, `b`,
  `c`, as a Mathlib `EuclideanGeometry.Sphere` (`circumsphere`, `center_eq_of_mem`).
* The key identity `inCircle_eq_mul`:
  `inCircle a b c d = orient a b c * (R² - |d - u|²)`, with `u` the circumcenter and `R` the
  circumradius.
* Hence for a counterclockwise triangle the determinant is positive, zero or negative exactly when
  `d` is inside, on or outside the circle through `a`, `b`, `c` (`inCircle_pos_iff`,
  `inCircle_eq_zero_iff`, `inCircle_neg_iff`), stated both with the circumcenter and with any
  Mathlib sphere through the three points (`inCircle_pos_iff_sphere`); for a clockwise triangle
  the signs flip (`inCircle_pos_iff_of_cw`).

Degenerate triangles are not hidden: for collinear `a b c` (`orient a b c = 0`) the theorems above
do not apply, and `not_exists_equidistant_of_collinear` shows why: three distinct collinear points
lie on no circle.

The integer version `inCircleI` is exact (`inCircle_toPoint2D` in `ExactCircle.lean`).
-/

namespace ComputationalGeometry

open Point2D

/-- The InCircle determinant. -/
noncomputable def inCircle (a b c d : Point2D) : ℝ :=
  Matrix.det !![a.x - d.x, a.y - d.y, (a.x - d.x) ^ 2 + (a.y - d.y) ^ 2;
                b.x - d.x, b.y - d.y, (b.x - d.x) ^ 2 + (b.y - d.y) ^ 2;
                c.x - d.x, c.y - d.y, (c.x - d.x) ^ 2 + (c.y - d.y) ^ 2]

/-- The InCircle determinant, expanded. -/
theorem inCircle_eq (a b c d : Point2D) :
    inCircle a b c d =
      (a.x - d.x) * ((b.y - d.y) * ((c.x - d.x) ^ 2 + (c.y - d.y) ^ 2) -
          ((b.x - d.x) ^ 2 + (b.y - d.y) ^ 2) * (c.y - d.y)) -
        (a.y - d.y) * ((b.x - d.x) * ((c.x - d.x) ^ 2 + (c.y - d.y) ^ 2) -
          ((b.x - d.x) ^ 2 + (b.y - d.y) ^ 2) * (c.x - d.x)) +
        ((a.x - d.x) ^ 2 + (a.y - d.y) ^ 2) * ((b.x - d.x) * (c.y - d.y) - (b.y - d.y) * (c.x - d.x)) := by
  rw [inCircle, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  ring

/-- Swapping two of the first three points negates the determinant. -/
theorem inCircle_swap₁₂ (a b c d : Point2D) : inCircle b a c d = -inCircle a b c d := by
  rw [inCircle_eq, inCircle_eq]; ring

theorem inCircle_swap₂₃ (a b c d : Point2D) : inCircle a c b d = -inCircle a b c d := by
  rw [inCircle_eq, inCircle_eq]; ring

/-- A cyclic permutation of the first three points keeps the determinant. -/
theorem inCircle_rotate (a b c d : Point2D) : inCircle b c a d = inCircle a b c d := by
  rw [inCircle_eq, inCircle_eq]; ring

/-- Translation keeps the determinant. -/
theorem inCircle_add_vec (a b c d v : Point2D) :
    inCircle (a + v) (b + v) (c + v) (d + v) = inCircle a b c d := by
  rw [inCircle_eq, inCircle_eq]; simp only [x_add, y_add]; ring

/-- A vertex is on its own circle. -/
theorem inCircle_self₁ (a b c : Point2D) : inCircle a b c a = 0 := by
  rw [inCircle_eq]; ring

theorem inCircle_self₂ (a b c : Point2D) : inCircle a b c b = 0 := by
  rw [inCircle_eq]; ring

theorem inCircle_self₃ (a b c : Point2D) : inCircle a b c c = 0 := by
  rw [inCircle_eq]; ring

/-! ## The circumcenter -/

/-- The center of the circle through `a`, `b`, `c`, for a nondegenerate triangle. (For a
degenerate one the formula divides by zero and is `a`; no claim is made about it.) -/
noncomputable def circumcenter (a b c : Point2D) : Point2D :=
  Point2D.mk
    (a.x + (sqDist b a * (c.y - a.y) - sqDist c a * (b.y - a.y)) / (2 * orient a b c))
    (a.y + (sqDist c a * (b.x - a.x) - sqDist b a * (c.x - a.x)) / (2 * orient a b c))

theorem sqDist_circumcenter_b {a b c : Point2D} (h : orient a b c ≠ 0) :
    sqDist b (circumcenter a b c) = sqDist a (circumcenter a b c) := by
  simp only [circumcenter, sqDist, orient, cross, x_mk, y_mk, x_sub, y_sub] at h ⊢
  field_simp
  ring

theorem sqDist_circumcenter_c {a b c : Point2D} (h : orient a b c ≠ 0) :
    sqDist c (circumcenter a b c) = sqDist a (circumcenter a b c) := by
  simp only [circumcenter, sqDist, orient, cross, x_mk, y_mk, x_sub, y_sub] at h ⊢
  field_simp
  ring

/-- The circumcenter is the only point equidistant from the three vertices. -/
theorem eq_circumcenter {a b c p : Point2D} (h : orient a b c ≠ 0)
    (hb : sqDist b p = sqDist a p) (hc : sqDist c p = sqDist a p) : p = circumcenter a b c := by
  have hub := sqDist_circumcenter_b h
  have huc := sqDist_circumcenter_c h
  set u := circumcenter a b c
  have h1 : (b.x - a.x) * (p.x - u.x) + (b.y - a.y) * (p.y - u.y) = 0 := by
    simp only [sqDist] at hb hub
    linear_combination (-(hb - hub)) / 2
  have h2 : (c.x - a.x) * (p.x - u.x) + (c.y - a.y) * (p.y - u.y) = 0 := by
    simp only [sqDist] at hc huc
    linear_combination (-(hc - huc)) / 2
  have ho : orient a b c = (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) := rfl
  have hx : orient a b c * (p.x - u.x) = 0 := by
    rw [ho]; linear_combination (c.y - a.y) * h1 - (b.y - a.y) * h2
  have hy : orient a b c * (p.y - u.y) = 0 := by
    rw [ho]; linear_combination (b.x - a.x) * h2 - (c.x - a.x) * h1
  apply Point2D.ext
  · have := (mul_eq_zero.mp hx).resolve_left h; linarith
  · have := (mul_eq_zero.mp hy).resolve_left h; linarith

/-- The key identity: the InCircle determinant is the orientation times the power of `d` with
respect to the circumcircle, negated. -/
theorem inCircle_eq_mul {a b c : Point2D} (h : orient a b c ≠ 0) (d : Point2D) :
    inCircle a b c d =
      orient a b c * (sqDist a (circumcenter a b c) - sqDist d (circumcenter a b c)) := by
  rw [inCircle_eq]
  simp only [circumcenter, sqDist, orient, cross, x_mk, y_mk, x_sub, y_sub] at h ⊢
  field_simp
  ring

/-! ## The sign of the determinant, for a counterclockwise triangle -/

theorem inCircle_pos_iff {a b c : Point2D} (h : 0 < orient a b c) (d : Point2D) :
    0 < inCircle a b c d ↔ dist d (circumcenter a b c) < dist a (circumcenter a b c) := by
  rw [inCircle_eq_mul h.ne', dist_lt_dist_iff_sqDist, mul_pos_iff_of_pos_left h, sub_pos]

theorem inCircle_eq_zero_iff {a b c : Point2D} (h : orient a b c ≠ 0) (d : Point2D) :
    inCircle a b c d = 0 ↔ dist d (circumcenter a b c) = dist a (circumcenter a b c) := by
  rw [inCircle_eq_mul h, dist_eq_dist_iff_sqDist, mul_eq_zero, sub_eq_zero]
  simp only [h, false_or]
  exact eq_comm

theorem inCircle_neg_iff {a b c : Point2D} (h : 0 < orient a b c) (d : Point2D) :
    inCircle a b c d < 0 ↔ dist a (circumcenter a b c) < dist d (circumcenter a b c) := by
  rw [inCircle_eq_mul h.ne', dist_lt_dist_iff_sqDist]
  constructor
  · intro hn
    by_contra hle
    have hle := not_lt.mp hle
    nlinarith
  · intro hlt
    nlinarith

/-- For a clockwise triangle the signs flip. -/
theorem inCircle_pos_iff_of_cw {a b c : Point2D} (h : orient a b c < 0) (d : Point2D) :
    0 < inCircle a b c d ↔ dist a (circumcenter a b c) < dist d (circumcenter a b c) := by
  rw [inCircle_eq_mul h.ne, dist_lt_dist_iff_sqDist]
  constructor
  · intro hp
    by_contra hle
    have hle := not_lt.mp hle
    nlinarith
  · intro hlt
    nlinarith

/-! ## Circles through three points, as Mathlib spheres -/

/-- The circle through `a`, `b` and `c`. -/
noncomputable def circumsphere (a b c : Point2D) : EuclideanGeometry.Sphere Point2D :=
  ⟨circumcenter a b c, dist a (circumcenter a b c)⟩

theorem mem_circumsphere {a b c : Point2D} (h : orient a b c ≠ 0) :
    a ∈ circumsphere a b c ∧ b ∈ circumsphere a b c ∧ c ∈ circumsphere a b c := by
  refine ⟨EuclideanGeometry.mem_sphere.mpr rfl, EuclideanGeometry.mem_sphere.mpr ?_,
    EuclideanGeometry.mem_sphere.mpr ?_⟩
  · show dist b (circumcenter a b c) = dist a (circumcenter a b c)
    rw [dist_eq_dist_iff_sqDist]; exact sqDist_circumcenter_b h
  · show dist c (circumcenter a b c) = dist a (circumcenter a b c)
    rw [dist_eq_dist_iff_sqDist]; exact sqDist_circumcenter_c h

/-- Every circle through the three vertices of a nondegenerate triangle is centred at the
circumcenter. -/
theorem center_eq_of_mem {a b c : Point2D} (h : orient a b c ≠ 0)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    s.center = circumcenter a b c := by
  rw [EuclideanGeometry.mem_sphere] at ha hb hc
  apply eq_circumcenter h
  · rw [sqDist_comm, sqDist_comm a, ← dist_eq_dist_iff_sqDist, dist_comm, dist_comm s.center, hb,
      ha]
  · rw [sqDist_comm, sqDist_comm a, ← dist_eq_dist_iff_sqDist, dist_comm, dist_comm s.center, hc,
      ha]

/-- There is exactly one circle through the vertices of a nondegenerate triangle. -/
theorem existsUnique_sphere {a b c : Point2D} (h : orient a b c ≠ 0) :
    ∃! s : EuclideanGeometry.Sphere Point2D, a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  refine ⟨circumsphere a b c, mem_circumsphere h, fun s ⟨ha, hb, hc⟩ => ?_⟩
  have hcen := center_eq_of_mem h ha hb hc
  refine EuclideanGeometry.Sphere.ext hcen ?_
  rw [EuclideanGeometry.mem_sphere] at ha
  show s.radius = dist a (circumcenter a b c)
  rw [← hcen, ha]

/-- **InCircle, geometrically.** For a counterclockwise triangle and any circle through its
vertices, the determinant is positive exactly when `d` is strictly inside that circle. -/
theorem inCircle_pos_iff_sphere {a b c : Point2D} (h : 0 < orient a b c)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (d : Point2D) :
    0 < inCircle a b c d ↔ dist d s.center < s.radius := by
  rw [inCircle_pos_iff h, ← center_eq_of_mem h.ne' ha hb hc, ← EuclideanGeometry.mem_sphere.mp ha]

theorem inCircle_eq_zero_iff_sphere {a b c : Point2D} (h : orient a b c ≠ 0)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (d : Point2D) :
    inCircle a b c d = 0 ↔ d ∈ s := by
  rw [inCircle_eq_zero_iff h, ← center_eq_of_mem h ha hb hc, EuclideanGeometry.mem_sphere,
    EuclideanGeometry.mem_sphere.mp ha]

theorem inCircle_neg_iff_sphere {a b c : Point2D} (h : 0 < orient a b c)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (d : Point2D) :
    inCircle a b c d < 0 ↔ s.radius < dist d s.center := by
  rw [inCircle_neg_iff h, ← center_eq_of_mem h.ne' ha hb hc, ← EuclideanGeometry.mem_sphere.mp ha]

/-! ## Degenerate triangles -/

/-- Three distinct collinear points lie on no circle: no point is equidistant from them. -/
theorem not_exists_equidistant_of_collinear {a b c : Point2D} (h : orient a b c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ p, sqDist b p = sqDist a p ∧ sqDist c p = sqDist a p := by
  rintro ⟨p, hb, hc⟩
  -- the perpendicular bisectors of `ab` and `ac` are parallel and distinct
  have ho : (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) = 0 := h
  simp only [sqDist] at hb hc
  have e1 : 2 * ((b.x - a.x) * p.x + (b.y - a.y) * p.y) = sqDist b 0 - sqDist a 0 := by
    simp only [sqDist, x_zero, y_zero]; linear_combination -hb
  have e2 : 2 * ((c.x - a.x) * p.x + (c.y - a.y) * p.y) = sqDist c 0 - sqDist a 0 := by
    simp only [sqDist, x_zero, y_zero]; linear_combination -hc
  simp only [sqDist, x_zero, y_zero, sub_zero] at e1 e2
  -- write `c - a = t (b - a)` along the common line
  have hba : b.x - a.x ≠ 0 ∨ b.y - a.y ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hab (Point2D.ext (by linarith [hcon.1]) (by linarith [hcon.2]))
  rcases hba with hx | hy
  · obtain ⟨t, ht⟩ : ∃ t, t = (c.x - a.x) / (b.x - a.x) := ⟨_, rfl⟩
    have hcx : c.x - a.x = t * (b.x - a.x) := by rw [ht, div_mul_cancel₀ _ hx]
    have hcy : c.y - a.y = t * (b.y - a.y) := by
      have : (b.x - a.x) * (c.y - a.y - t * (b.y - a.y)) = 0 := by
        linear_combination ho + (b.y - a.y) * hcx
      have := (mul_eq_zero.mp this).resolve_left hx; linarith
    have key : t * (t - 1) * ((b.x - a.x) ^ 2 + (b.y - a.y) ^ 2) = 0 := by
      have hcx' : c.x = a.x + t * (b.x - a.x) := by linarith
      have hcy' : c.y = a.y + t * (b.y - a.y) := by linarith
      rw [hcx', hcy'] at e2
      linear_combination t * e1 - e2
    have hpos : 0 < (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 := by positivity
    rcases mul_eq_zero.mp key with h0 | h0
    · rcases mul_eq_zero.mp h0 with ht | ht
      · exact hac (Point2D.ext (by rw [ht] at hcx; linarith) (by rw [ht] at hcy; linarith))
      · exact hbc (Point2D.ext (by rw [sub_eq_zero.mp ht] at hcx; linarith)
          (by rw [sub_eq_zero.mp ht] at hcy; linarith))
    · exact hpos.ne' h0
  · obtain ⟨t, ht⟩ : ∃ t, t = (c.y - a.y) / (b.y - a.y) := ⟨_, rfl⟩
    have hcy : c.y - a.y = t * (b.y - a.y) := by rw [ht, div_mul_cancel₀ _ hy]
    have hcx : c.x - a.x = t * (b.x - a.x) := by
      have : (b.y - a.y) * (c.x - a.x - t * (b.x - a.x)) = 0 := by
        linear_combination -ho + (b.x - a.x) * hcy
      have := (mul_eq_zero.mp this).resolve_left hy; linarith
    have key : t * (t - 1) * ((b.x - a.x) ^ 2 + (b.y - a.y) ^ 2) = 0 := by
      have hcx' : c.x = a.x + t * (b.x - a.x) := by linarith
      have hcy' : c.y = a.y + t * (b.y - a.y) := by linarith
      rw [hcx', hcy'] at e2
      linear_combination t * e1 - e2
    have hpos : 0 < (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 := by positivity
    rcases mul_eq_zero.mp key with h0 | h0
    · rcases mul_eq_zero.mp h0 with ht | ht
      · exact hac (Point2D.ext (by rw [ht] at hcx; linarith) (by rw [ht] at hcy; linarith))
      · exact hbc (Point2D.ext (by rw [sub_eq_zero.mp ht] at hcx; linarith)
          (by rw [sub_eq_zero.mp ht] at hcy; linarith))
    · exact hpos.ne' h0

end ComputationalGeometry
