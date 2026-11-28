import LeanComputationalGeometry.Circle
import LeanComputationalGeometry.Polygon.Convex
import LeanComputationalGeometry.Polygon.EraseVertex

/-!
# Geometric transformations, duality and a reduction

**Transformations.** A linear map `linMap a b c d` of the plane multiplies orientations by its
determinant `a d - b c` (`orient_linMap`), so it keeps orientations exactly when the determinant
is positive and reverses them when it is negative (a reflection: `orient_reflectX`). Rotations
keep orientations, squared distances and the InCircle determinant (`orient_rotation`,
`sqDist_rotation`, `inCircle_rotation`); uniform scaling by `k` multiplies the InCircle
determinant by `k ^ 4` (`inCircle_scale`), so the sign of every predicate of this library is
invariant under orientation-preserving similarities.

**Duality.** The point `(m, c)` and the line `y = m x - c` are dual (`dualLine`, `dualPoint`).
Duality keeps incidence and the above/below relation: `p` is above `ℓ` exactly when the dual of `ℓ`
is above the dual of `p` (`dual_aboveBy`, `dual_above_iff`, `dual_incident_iff`), and it is an
involution (`dualPoint_dualLine`).

**Reduction: sorting to convex hulls.** Lifting reals to the parabola, `x ↦ (x, x²)`,
`orient (lift x) (lift y) (lift z) = (y - x) (z - x) (z - y)` (`orient_lift`), so the lifted
points of a strictly increasing sequence, in that order, form a convex polygon
(`liftRing_locallyConvex`, `liftRing_verticesLeft`): every lifted point is a hull vertex, and a
convex hull algorithm that lists the hull counterclockwise from the leftmost vertex sorts. This is
the classical reduction behind the `Ω(n log n)` lower bound for convex hulls; the lower bound for
sorting itself (in the algebraic decision tree model) is not formalised.
-/

namespace ComputationalGeometry

open Point2D

/-! ## Linear maps and orientation -/

/-- The linear map with matrix `[[a, b], [c, d]]`. -/
noncomputable def linMap (a b c d : ℝ) (p : Point2D) : Point2D :=
  Point2D.mk (a * p.x + b * p.y) (c * p.x + d * p.y)

/-- A linear map multiplies orientations by its determinant. -/
theorem orient_linMap (a b c d : ℝ) (p q r : Point2D) :
    orient (linMap a b c d p) (linMap a b c d q) (linMap a b c d r) =
      (a * d - b * c) * orient p q r := by
  simp only [linMap, orient, cross, x_sub, y_sub, x_mk, y_mk]; ring

/-- The reflection in the `x`-axis reverses orientations. -/
theorem orient_reflectX (p q r : Point2D) :
    orient (linMap 1 0 0 (-1) p) (linMap 1 0 0 (-1) q) (linMap 1 0 0 (-1) r) = -orient p q r := by
  rw [orient_linMap]; ring

/-- The rotation by `θ`. -/
noncomputable def rotation (θ : ℝ) : Point2D → Point2D :=
  linMap (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ)

theorem orient_rotation (θ : ℝ) (p q r : Point2D) :
    orient (rotation θ p) (rotation θ q) (rotation θ r) = orient p q r := by
  rw [rotation, orient_linMap]
  have := Real.cos_sq_add_sin_sq θ
  linear_combination orient p q r * this

theorem sqDist_rotation (θ : ℝ) (p q : Point2D) :
    sqDist (rotation θ p) (rotation θ q) = sqDist p q := by
  simp only [rotation, linMap, sqDist, x_mk, y_mk]
  have := Real.cos_sq_add_sin_sq θ
  linear_combination ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) * this

/-- The InCircle determinant through squared distances and orientations, all measured from `d`. -/
theorem inCircle_eq_sqDist_orient (a b c d : Point2D) :
    inCircle a b c d = sqDist a d * orient d b c - sqDist b d * orient d a c +
      sqDist c d * orient d a b := by
  rw [inCircle_eq]; simp only [sqDist, orient, cross, x_sub, y_sub]; ring

theorem inCircle_rotation (θ : ℝ) (a b c d : Point2D) :
    inCircle (rotation θ a) (rotation θ b) (rotation θ c) (rotation θ d) = inCircle a b c d := by
  simp only [inCircle_eq_sqDist_orient, orient_rotation, sqDist_rotation]

/-- Scaling by `k` multiplies the InCircle determinant by `k ^ 4`. -/
theorem inCircle_scale (k : ℝ) (a b c d : Point2D) :
    inCircle (k • a) (k • b) (k • c) (k • d) = k ^ 4 * inCircle a b c d := by
  rw [inCircle_eq, inCircle_eq]; simp only [x_smul, y_smul]; ring

/-! ## Point–line duality -/

/-- The line `y = m x - c` dual to the point `(m, c)`, as its slope and intercept. -/
def dualLine (p : Point2D) : ℝ × ℝ := (p.x, -p.y)

/-- The point dual to the line `y = m x + c`. -/
noncomputable def dualPoint (ℓ : ℝ × ℝ) : Point2D := Point2D.mk ℓ.1 (-ℓ.2)

/-- How far `p` is above the line `y = m x + c`. -/
def aboveBy (ℓ : ℝ × ℝ) (p : Point2D) : ℝ := p.y - (ℓ.1 * p.x + ℓ.2)

theorem dualPoint_dualLine (p : Point2D) : dualPoint (dualLine p) = p := by
  ext <;> simp [dualPoint, dualLine]

/-- Duality keeps the vertical distance: `p` is as far above `ℓ` as the dual of `ℓ` is above the
dual of `p`. -/
theorem dual_aboveBy (ℓ : ℝ × ℝ) (p : Point2D) :
    aboveBy (dualLine p) (dualPoint ℓ) = aboveBy ℓ p := by
  simp only [aboveBy, dualLine, dualPoint, x_mk, y_mk]; ring

/-- `p` lies above `ℓ` exactly when the dual of `ℓ` lies above the dual of `p`. -/
theorem dual_above_iff (ℓ : ℝ × ℝ) (p : Point2D) :
    0 < aboveBy ℓ p ↔ 0 < aboveBy (dualLine p) (dualPoint ℓ) := by
  rw [dual_aboveBy]

/-- Duality keeps incidence. -/
theorem dual_incident_iff (ℓ : ℝ × ℝ) (p : Point2D) :
    aboveBy ℓ p = 0 ↔ aboveBy (dualLine p) (dualPoint ℓ) = 0 := by
  rw [dual_aboveBy]

/-! ## Lifting to the parabola: sorting reduces to convex hulls -/

/-- The point `(x, x²)` on the parabola. -/
noncomputable def lift (x : ℝ) : Point2D := Point2D.mk x (x ^ 2)

theorem orient_lift (x y z : ℝ) : orient (lift x) (lift y) (lift z) = (y - x) * (z - x) * (z - y) := by
  simp only [lift, orient, cross, x_sub, y_sub, x_mk, y_mk]; ring

/-- Three lifted points in increasing order turn left. -/
theorem orient_lift_pos {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    0 < orient (lift x) (lift y) (lift z) := by
  rw [orient_lift]
  have h1 : 0 < y - x := by linarith
  have h2 : 0 < z - x := by linarith
  have h3 : 0 < z - y := by linarith
  positivity

/-- The ring of lifted points of a sequence. -/
noncomputable def liftRing {n : ℕ} (x : Fin n → ℝ) : RawPolygon := ⟨n, fun i => lift (x i)⟩

/-- The lifted ring of a strictly increasing sequence of at least three reals turns left at every
vertex. -/
theorem liftRing_locallyConvex {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (h3 : 3 ≤ n) :
    (liftRing x).LocallyConvex := by
  intro i
  show 0 < orient (lift (x ((liftRing x).prev i))) (lift (x i)) (lift (x ((liftRing x).next i)))
  rw [orient_lift]
  have hp := RawPolygon.val_prev_eq_ite (liftRing x) i
  have hn := RawPolygon.val_next_eq_ite (liftRing x) i
  have hN : (liftRing x).n = n := rfl
  set p := (liftRing x).prev i
  set q := (liftRing x).next i
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · -- first vertex: the previous one is the last, the next one is after it
    rw [ite_eq_left h0] at hp
    rw [ite_eq_right (by omega)] at hn
    have h1 : x i < x q := hx (Fin.lt_def.mpr (by omega))
    have h2 : x q < x p := hx (Fin.lt_def.mpr (by omega))
    have a1 : 0 < x q - x i := by linarith
    have a2 : x i - x p < 0 := by linarith
    have a3 : x q - x p < 0 := by linarith
    nlinarith [mul_pos_of_neg_of_neg a2 a3]
  · rw [ite_eq_right h0] at hp
    by_cases hl : i.val + 1 = n
    · rw [ite_eq_left (by omega)] at hn
      have h1 : x p < x i := hx (Fin.lt_def.mpr (by omega))
      have h2 : x q < x p := hx (Fin.lt_def.mpr (by omega))
      have a1 : 0 < x i - x p := by linarith
      have a2 : x q - x p < 0 := by linarith
      have a3 : x q - x i < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg a2 a3]
    · rw [ite_eq_right (by omega)] at hn
      have h1 : x p < x i := hx (Fin.lt_def.mpr (by omega))
      have h2 : x i < x q := hx (Fin.lt_def.mpr (by omega))
      have a1 : 0 < x i - x p := by linarith
      have a2 : 0 < x q - x p := by linarith
      have a3 : 0 < x q - x i := by linarith
      positivity

/-- Every lifted point is on the left of, or on, every edge of the lifted ring. -/
theorem liftRing_verticesLeft {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (liftRing x).VerticesLeft := by
  intro i j
  show 0 ≤ orient (lift (x i)) (lift (x ((liftRing x).next i))) (lift (x j))
  rw [orient_lift]
  have hn := RawPolygon.val_next_eq_ite (liftRing x) i
  have hN : (liftRing x).n = n := rfl
  set q := (liftRing x).next i
  have hi := i.isLt
  have hj := j.isLt
  have mono : ∀ a b : Fin n, a.val ≤ b.val → x a ≤ x b := fun a b h => hx.monotone (Fin.le_def.mpr h)
  by_cases hl : i.val + 1 = n
  · -- the closing edge, from the last vertex back to the first
    rw [ite_eq_left (by omega)] at hn
    have a1 : x q ≤ x i := mono q i (by omega)
    have a2 : x j ≤ x i := mono j i (by omega)
    have a3 : x q ≤ x j := mono q j (by omega)
    have : 0 ≤ (x i - x q) * (x i - x j) * (x j - x q) := by
      apply mul_nonneg (mul_nonneg _ _) <;> linarith
    nlinarith [this]
  · rw [ite_eq_right (by omega)] at hn
    have a1 : x i < x q := hx (Fin.lt_def.mpr (by omega))
    rcases le_or_gt j.val i.val with hji | hji
    · have a2 : x j ≤ x i := mono j i hji
      have : 0 ≤ (x q - x i) * (x i - x j) * (x q - x j) := by
        apply mul_nonneg (mul_nonneg _ _) <;> linarith
      nlinarith [this]
    · have a2 : x q ≤ x j := mono q j (by omega)
      have : 0 ≤ (x q - x i) * (x j - x i) * (x j - x q) := by
        apply mul_nonneg (mul_nonneg _ _) <;> linarith
      exact this

/-- The lifted points of a strictly increasing sequence form a convex polygon in sorted order, whose
region is the convex hull of the lifted points. -/
theorem liftRing_halfPlanes_eq_convexHull {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (h3 : 3 ≤ n) :
    (liftRing x).halfPlanes = convexHull ℝ (Set.range fun i => lift (x i)) :=
  RawPolygon.halfPlanes_eq_convexHull (liftRing_locallyConvex hx h3) (liftRing_verticesLeft hx)
    (by show 0 < n; omega)

end ComputationalGeometry
