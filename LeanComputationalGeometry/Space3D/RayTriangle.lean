import LeanComputationalGeometry.Space3D.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Ray–triangle intersection (Möller–Trumbore / Cramer)

For a ray `o + t • dir` (`t ≥ 0`) and a triangle `a b c`, with `e₁ = b - a`, `e₂ = c - a`,
`s = o - a`, the Möller–Trumbore quantities are

```
det = e₁ · (dir × e₂),  u = s · (dir × e₂) / det,  v = dir · (s × e₁) / det,
t = e₂ · (s × e₁) / det.
```

Proved here (over `ℝ`, with `inner` and `cross3`, i.e. Mathlib's `⨯₃`):

* `det = -orient3d a b c (a + dir)` (`mtDet_eq`): it vanishes exactly when `dir` is parallel to the
  triangle's plane (or the triangle is degenerate);
* if `det ≠ 0`, `(t, u, v)` solves `o + t • dir = a + u • e₁ + v • e₂` (`mt_solves`) and is the
  only solution (`mt_unique`);
* the closed triangle `convexHull ℝ {a, b, c}` is `{a + u • e₁ + v • e₂ | 0 ≤ u, 0 ≤ v, u + v ≤ 1}`
  (`mem_convexHull_triple_iff`);
* hence, if `det ≠ 0`, the ray meets the closed triangle iff
  `0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1` (`rayHitsTriangle_iff`);
* parallel case, stated honestly: if `det = 0`, `orient3d a b c` is constant along the line
  (`orient3d_along_of_mtDet_eq_zero`); so if moreover `o` is off the plane of a nondegenerate
  triangle, the ray misses the triangle (`not_rayHits_of_mtDet_eq_zero`). If `det = 0` and the ray
  lies *in* the plane it may or may not meet the triangle; this file does not decide that case,
  and the computable test `rayHitsTriangleQ` simply answers `false` there (see the examples).

The computable layer works on rational points `QPoint3` and is linked by cast theorems
(`mtDetQ_cast`, `mtTQ_cast`, ...) and `rayHitsTriangle_iff_rayHitsTriangleQ`.
-/

namespace ComputationalGeometry

open Set Point3D

/-! ## The closed triangle in barycentric form -/

/-- The closed triangle `convexHull ℝ {a, b, c}` in edge-vector form. -/
theorem mem_convexHull_triple_iff (a b c p : Point3D) :
    p ∈ convexHull ℝ ({a, b, c} : Set Point3D) ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ p = a + u • (b - a) + v • (c - a) := by
  constructor
  · intro hp
    let S : Set Point3D :=
      {q | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ q = a + u • (b - a) + v • (c - a)}
    have hconv : Convex ℝ S := by
      rintro x ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩ y ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α * u₁ + β * u₂, α * v₁ + β * v₂, by positivity, by positivity, ?_, ?_⟩
      · nlinarith
      · obtain rfl : α = 1 - β := by linarith
        module
    refine convexHull_min (t := S) ?_ hconv hp
    simp only [insert_subset_iff, singleton_subset_iff]
    refine ⟨⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩, ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      by simp⟩, ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩⟩
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have := (convex_convexHull ℝ ({a, b, c} : Set Point3D)).sum_mem (t := Finset.univ)
      (w := ![1 - u - v, u, v]) (z := ![a, b, c]) ?_ ?_ ?_
    · convert this using 1
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      module
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

/-! ## Möller–Trumbore over `ℝ` -/

section Real

variable (o dir a b c : Point3D)

/-- The Möller–Trumbore determinant `e₁ · (dir × e₂)`. -/
noncomputable def mtDet : ℝ := inner ℝ (b - a) (cross3 dir (c - a))
/-- The ray parameter. -/
noncomputable def mtT : ℝ := inner ℝ (c - a) (cross3 (o - a) (b - a)) / mtDet dir a b c
/-- The first barycentric coordinate (weight of `b`). -/
noncomputable def mtU : ℝ := inner ℝ (o - a) (cross3 dir (c - a)) / mtDet dir a b c
/-- The second barycentric coordinate (weight of `c`). -/
noncomputable def mtV : ℝ := inner ℝ dir (cross3 (o - a) (b - a)) / mtDet dir a b c

theorem mtDet_eq : mtDet dir a b c = -orient3d a b c (a + dir) := by
  simp only [mtDet, inner_eq_coords, orient3d_def, x_cross3, y_cross3, z_cross3, x_sub, y_sub,
    z_sub, x_add, y_add, z_add]
  ring

variable {o dir a b c}

/-- If `det ≠ 0`, the computed `(t, u, v)` solves the ray–plane equation. -/
theorem mt_solves (h : mtDet dir a b c ≠ 0) :
    o + mtT o dir a b c • dir =
      a + mtU o dir a b c • (b - a) + mtV o dir a b c • (c - a) := by
  have ht : mtT o dir a b c * mtDet dir a b c = inner ℝ (c - a) (cross3 (o - a) (b - a)) :=
    div_mul_cancel₀ _ h
  have hu : mtU o dir a b c * mtDet dir a b c = inner ℝ (o - a) (cross3 dir (c - a)) :=
    div_mul_cancel₀ _ h
  have hv : mtV o dir a b c * mtDet dir a b c = inner ℝ dir (cross3 (o - a) (b - a)) :=
    div_mul_cancel₀ _ h
  generalize mtT o dir a b c = T at ht ⊢
  generalize mtU o dir a b c = U at hu ⊢
  generalize mtV o dir a b c = V at hv ⊢
  simp only [mtDet, inner_eq_coords, x_cross3, y_cross3, z_cross3, x_sub, y_sub,
    z_sub] at h ht hu hv
  refine Point3D.ext ?_ ?_ ?_ <;>
    simp only [x_add, y_add, z_add, x_smul, y_smul, z_smul, x_sub, y_sub, z_sub] <;>
    apply mul_left_cancel₀ h
  · linear_combination dir.x * ht - (b.x - a.x) * hu - (c.x - a.x) * hv
  · linear_combination dir.y * ht - (b.y - a.y) * hu - (c.y - a.y) * hv
  · linear_combination dir.z * ht - (b.z - a.z) * hu - (c.z - a.z) * hv

/-- If `det ≠ 0`, the solution is unique. -/
theorem mt_unique (h : mtDet dir a b c ≠ 0) {t u v : ℝ}
    (hs : o + t • dir = a + u • (b - a) + v • (c - a)) :
    t = mtT o dir a b c ∧ u = mtU o dir a b c ∧ v = mtV o dir a b c := by
  have h₀ := mt_solves (o := o) h
  set T := mtT o dir a b c
  set U := mtU o dir a b c
  set V := mtV o dir a b c
  have ex := congrArg Point3D.x hs
  have ey := congrArg Point3D.y hs
  have ez := congrArg Point3D.z hs
  have fx := congrArg Point3D.x h₀
  have fy := congrArg Point3D.y h₀
  have fz := congrArg Point3D.z h₀
  simp only [x_add, y_add, z_add, x_smul, y_smul, z_smul, x_sub, y_sub, z_sub] at ex ey ez fx fy fz
  simp only [mtDet, inner_eq_coords, x_cross3, y_cross3, z_cross3, x_sub, y_sub, z_sub] at h
  refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ h
  · linear_combination
      ((b.y - a.y) * (c.z - a.z) - (b.z - a.z) * (c.y - a.y)) * (fx - ex) +
      ((b.z - a.z) * (c.x - a.x) - (b.x - a.x) * (c.z - a.z)) * (fy - ey) +
      ((b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)) * (fz - ez)
  · linear_combination
      (dir.y * (c.z - a.z) - dir.z * (c.y - a.y)) * (fx - ex) +
      (dir.z * (c.x - a.x) - dir.x * (c.z - a.z)) * (fy - ey) +
      (dir.x * (c.y - a.y) - dir.y * (c.x - a.x)) * (fz - ez)
  · linear_combination
      -((dir.y * (b.z - a.z) - dir.z * (b.y - a.y)) * (fx - ex) +
      (dir.z * (b.x - a.x) - dir.x * (b.z - a.z)) * (fy - ey) +
      (dir.x * (b.y - a.y) - dir.y * (b.x - a.x)) * (fz - ez))

/-- The ray from `o` in direction `dir` meets the closed triangle `a b c`. -/
def RayHitsTriangle (o dir a b c : Point3D) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ o + t • dir ∈ convexHull ℝ ({a, b, c} : Set Point3D)

/-- If `det ≠ 0`, the ray meets the closed triangle exactly when the computed `(t, u, v)`
satisfy the four sign conditions. -/
theorem rayHitsTriangle_iff (h : mtDet dir a b c ≠ 0) :
    RayHitsTriangle o dir a b c ↔
      0 ≤ mtT o dir a b c ∧ 0 ≤ mtU o dir a b c ∧ 0 ≤ mtV o dir a b c ∧
        mtU o dir a b c + mtV o dir a b c ≤ 1 := by
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨u, v, hu, hv, huv, he⟩ := (mem_convexHull_triple_iff a b c _).mp hp
    obtain ⟨rfl, rfl, rfl⟩ := mt_unique h he
    exact ⟨ht, hu, hv, huv⟩
  · rintro ⟨ht, hu, hv, huv⟩
    exact ⟨_, ht, (mem_convexHull_triple_iff a b c _).mpr ⟨_, _, hu, hv, huv, mt_solves h⟩⟩

/-- Parallel case: if `det = 0`, `orient3d a b c` is constant along the line `o + t • dir`. -/
theorem orient3d_along_of_mtDet_eq_zero (h : mtDet dir a b c = 0) (t : ℝ) :
    orient3d a b c (o + t • dir) = orient3d a b c o := by
  rw [mtDet_eq, neg_eq_zero] at h
  have : orient3d a b c (o + t • dir) = orient3d a b c o + t * orient3d a b c (a + dir) := by
    simp only [orient3d_def, x_add, y_add, z_add, x_smul, y_smul, z_smul]; ring
  rw [this, h, mul_zero, add_zero]

/-- Parallel case: if `det = 0` and `o` is off the plane of the triangle, the ray misses it. -/
theorem not_rayHits_of_mtDet_eq_zero (h : mtDet dir a b c = 0) (ho : orient3d a b c o ≠ 0) :
    ¬ RayHitsTriangle o dir a b c := by
  rintro ⟨t, -, hp⟩
  obtain ⟨u, v, -, -, -, he⟩ := (mem_convexHull_triple_iff a b c _).mp hp
  apply ho
  rw [← orient3d_along_of_mtDet_eq_zero h t, he]
  simp only [orient3d_def, x_add, y_add, z_add, x_smul, y_smul, z_smul, x_sub, y_sub, z_sub]
  ring

end Real

/-! ## The exact rational layer -/

/-- A point of space with rational coordinates. -/
structure QPoint3 where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

namespace QPoint3

/-- The point of space with these coordinates. -/
noncomputable def toPoint3D (p : QPoint3) : Point3D := Point3D.mk p.x p.y p.z

@[simp] theorem x_toPoint3D (p : QPoint3) : p.toPoint3D.x = (p.x : ℝ) := rfl
@[simp] theorem y_toPoint3D (p : QPoint3) : p.toPoint3D.y = (p.y : ℝ) := rfl
@[simp] theorem z_toPoint3D (p : QPoint3) : p.toPoint3D.z = (p.z : ℝ) := rfl

/-- Coordinatewise difference. -/
def sub (p q : QPoint3) : QPoint3 := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
/-- Cross product. -/
def cross (p q : QPoint3) : QPoint3 :=
  ⟨p.y * q.z - p.z * q.y, p.z * q.x - p.x * q.z, p.x * q.y - p.y * q.x⟩
/-- Dot product. -/
def dot (p q : QPoint3) : ℚ := p.x * q.x + p.y * q.y + p.z * q.z

end QPoint3

open QPoint3

/-- Exact Möller–Trumbore determinant. -/
def mtDetQ (dir a b c : QPoint3) : ℚ := dot (sub b a) (cross dir (sub c a))
/-- Exact ray parameter. -/
def mtTQ (o dir a b c : QPoint3) : ℚ := dot (sub c a) (cross (sub o a) (sub b a)) / mtDetQ dir a b c
/-- Exact first barycentric coordinate. -/
def mtUQ (o dir a b c : QPoint3) : ℚ := dot (sub o a) (cross dir (sub c a)) / mtDetQ dir a b c
/-- Exact second barycentric coordinate. -/
def mtVQ (o dir a b c : QPoint3) : ℚ := dot dir (cross (sub o a) (sub b a)) / mtDetQ dir a b c

/-- The exact ray–triangle test. It answers `false` whenever `det = 0` (parallel case), including
the case of a ray lying in the triangle's plane and crossing it. -/
def rayHitsTriangleQ (o dir a b c : QPoint3) : Bool :=
  decide (mtDetQ dir a b c ≠ 0 ∧ 0 ≤ mtTQ o dir a b c ∧ 0 ≤ mtUQ o dir a b c ∧
    0 ≤ mtVQ o dir a b c ∧ mtUQ o dir a b c + mtVQ o dir a b c ≤ 1)

section Cast

variable (o dir a b c : QPoint3)

theorem mtDetQ_cast :
    (mtDetQ dir a b c : ℝ) = mtDet dir.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D := by
  simp only [mtDetQ, mtDet, dot, cross, sub, inner_eq_coords, x_cross3, y_cross3, z_cross3, x_sub,
    y_sub, z_sub, x_toPoint3D, y_toPoint3D, z_toPoint3D]
  push_cast; ring

theorem mtTQ_cast :
    (mtTQ o dir a b c : ℝ) = mtT o.toPoint3D dir.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D := by
  rw [mtTQ, mtT, Rat.cast_div, mtDetQ_cast]
  congr 1
  simp only [dot, cross, sub, inner_eq_coords, x_cross3, y_cross3, z_cross3, x_sub,
    y_sub, z_sub, x_toPoint3D, y_toPoint3D, z_toPoint3D]
  push_cast; ring

theorem mtUQ_cast :
    (mtUQ o dir a b c : ℝ) = mtU o.toPoint3D dir.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D := by
  rw [mtUQ, mtU, Rat.cast_div, mtDetQ_cast]
  congr 1
  simp only [dot, cross, sub, inner_eq_coords, x_cross3, y_cross3, z_cross3, x_sub,
    y_sub, z_sub, x_toPoint3D, y_toPoint3D, z_toPoint3D]
  push_cast; ring

theorem mtVQ_cast :
    (mtVQ o dir a b c : ℝ) = mtV o.toPoint3D dir.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D := by
  rw [mtVQ, mtV, Rat.cast_div, mtDetQ_cast]
  congr 1
  simp only [dot, cross, sub, inner_eq_coords, x_cross3, y_cross3, z_cross3, x_sub,
    y_sub, z_sub, x_toPoint3D, y_toPoint3D, z_toPoint3D]
  push_cast; ring

/-- If `det ≠ 0`, the exact test decides whether the ray meets the closed triangle. -/
theorem rayHitsTriangle_iff_rayHitsTriangleQ (h : mtDetQ dir a b c ≠ 0) :
    RayHitsTriangle o.toPoint3D dir.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D ↔
      rayHitsTriangleQ o dir a b c = true := by
  have h' : mtDet dir.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D ≠ 0 := by
    rw [← mtDetQ_cast]; exact_mod_cast h
  rw [rayHitsTriangle_iff h', rayHitsTriangleQ, decide_eq_true_eq, ← mtTQ_cast, ← mtUQ_cast,
    ← mtVQ_cast]
  simp only [h, ne_eq, not_false_eq_true, true_and]
  norm_cast

end Cast

end ComputationalGeometry
