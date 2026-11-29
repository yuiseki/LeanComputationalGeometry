import LeanComputationalGeometry.HullDecision
import LeanComputationalGeometry.Space3D.RayTriangle
import LeanComputationalGeometry.Space3D.TriTri

/-!
# Complete triangle–triangle and ray–triangle intersection tests

Both questions are reduced to membership of the origin in the convex hull of
finitely many points, decided exactly by `Hull.InHull` (`HullDecision.lean`).
No case analysis on degeneracies is needed, and none is hidden: coplanar
triangles, contact at a vertex or along an edge, partial overlap,
containment, triangles degenerated to segments or points, rays parallel to or
inside the triangle's plane, rays starting inside or on the boundary, and the
zero direction are all covered by the same theorems.

## Two finite hulls

`conv A ∩ conv B ≠ ∅ ⟺ 0 ∈ conv A − conv B = conv (A − B)`
(`hulls_meet_iff`, from Mathlib's `convexHull_sub`), with `A − B` the finite
family of differences (`diffs`).

## R8: triangle–triangle (complete)

Specification: `TrianglesIntersect a b c p q r`, the closed triangles share a
point. `triTriQ` on rational points is **sound and complete**
(`triTriQ_iff`). The plane-separation filter of `TriTri.lean` is a fast
sufficient test for disjointness; this one decides.

## R9: ray–triangle (complete)

Specification: `RayHitsTriangle o d a b c`, some `o + t d` with `t ≥ 0` lies in
the closed triangle. **The zero direction is allowed**: the ray is then the
single point `o` (`rayHits_zero_iff`).

* **Truncation**: a hit can only occur for `t ≤ L`, where
  `L = max(0, maxᵥ ⟨v − o, d⟩) / ⟨d, d⟩` (`rayReach`), because `⟨x − o, d⟩` is at
  most its maximum over the vertices on the triangle; hence the ray meets the
  triangle iff the segment `[o, o + L d]` does (`rayHits_iff_segment`), which is
  a hull–hull question. `rayTriQ` on rational data is **sound and complete**
  (`rayTriQ_iff`).
* **Hit parameters**: the set of `t ≥ 0` with a hit is convex and closed
  (`hitSet_convex`, `hitSet_isClosed`), so it is empty, a point, or a closed
  interval (the coplanar case can give a nondegenerate interval); it is
  bounded for `d ≠ 0` (`hitSet_subset_Icc`); a **first hit** exists exactly
  when the ray meets the triangle (`exists_first_hit`), and its barycentric
  coordinates are given by `mem_convexHull_triple_iff`. For a non-parallel ray
  the hit is unique (`mt_unique` of `RayTriangle.lean`).
-/

namespace ComputationalGeometry

open Set Hull
open scoped Pointwise

/-! ## Two finite hulls -/

section Hulls

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-- The differences `A i − B j`. -/
def diffs {a b : ℕ} (A : Fin a → V) (B : Fin b → V) : Fin (a * b) → V :=
  fun k => A (finProdFinEquiv.symm k).1 - B (finProdFinEquiv.symm k).2

omit [Module K V] in
theorem range_diffs {a b : ℕ} (A : Fin a → V) (B : Fin b → V) :
    range (diffs A B) = range A - range B := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨finProdFinEquiv (i, j), by simp [diffs]⟩

/-- **Two finite hulls meet iff the origin is in the hull of the differences.** -/
theorem hulls_meet_iff {a b : ℕ} (A : Fin a → V) (B : Fin b → V) :
    (convexHull K (range A) ∩ convexHull K (range B)).Nonempty ↔
      (0 : V) ∈ convexHull K (range (diffs A B)) := by
  rw [range_diffs, convexHull_sub]
  constructor
  · rintro ⟨x, hA, hB⟩; exact ⟨x, hA, x, hB, sub_self x⟩
  · rintro ⟨x, hx, y, hy, h⟩
    rw [sub_eq_zero.mp h] at hx
    exact ⟨y, hx, hy⟩

end Hulls

/-! ## Points of space as vectors -/

/-- Coordinates of a point of space. -/
noncomputable def vecEquiv : Point3D ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)

theorem mem_convexHull_vec {s : Set Point3D} {p : Point3D} :
    p ∈ convexHull ℝ s ↔ vecEquiv p ∈ convexHull ℝ (vecEquiv '' s) := by
  have := LinearMap.image_convexHull vecEquiv.toLinearMap s
  simp only [LinearEquiv.coe_coe] at this
  rw [← this]
  exact (vecEquiv.injective.mem_set_image).symm

theorem inter_nonempty_vec (s t : Set Point3D) :
    (s ∩ t).Nonempty ↔ (vecEquiv '' s ∩ vecEquiv '' t).Nonempty := by
  rw [← image_inter vecEquiv.injective, image_nonempty]

theorem convexHull_inter_vec (s t : Set Point3D) :
    (convexHull ℝ s ∩ convexHull ℝ t).Nonempty ↔
      (convexHull ℝ (vecEquiv '' s) ∩ convexHull ℝ (vecEquiv '' t)).Nonempty := by
  have h1 := LinearMap.image_convexHull vecEquiv.toLinearMap s
  have h2 := LinearMap.image_convexHull vecEquiv.toLinearMap t
  simp only [LinearEquiv.coe_coe] at h1 h2
  rw [inter_nonempty_vec, h1, h2]

/-- Rational coordinates. -/
def qvec (p : QPoint3) : Fin 3 → ℚ := ![p.x, p.y, p.z]

theorem cast_qvec (p : QPoint3) : (fun i => (qvec p i : ℝ)) = vecEquiv p.toPoint3D := by
  ext i; fin_cases i <;> rfl

theorem image_triple_vec (a b c : Point3D) :
    vecEquiv '' ({a, b, c} : Set Point3D) = range ![vecEquiv a, vecEquiv b, vecEquiv c] := by
  ext x; simp; tauto

theorem image_pair_vec (a b : Point3D) :
    vecEquiv '' ({a, b} : Set Point3D) = range ![vecEquiv a, vecEquiv b] := by
  ext x; simp; tauto

/-- Casting a family of rational vectors. -/
theorem range_cast_diffs {a b : ℕ} (A : Fin a → Fin 3 → ℚ) (B : Fin b → Fin 3 → ℚ) :
    (range fun k i => ((diffs A B k i : ℚ) : ℝ)) =
      range (diffs (fun j i => (A j i : ℝ)) (fun j i => (B j i : ℝ))) := by
  refine congrArg Set.range (funext fun k => funext fun i => ?_)
  simp only [diffs, Pi.sub_apply, Rat.cast_sub]

/-- Rational hull–hull test, decided exactly. -/
theorem inHull_diffs_rat_iff {a b : ℕ} (A : Fin a → Fin 3 → ℚ) (B : Fin b → Fin 3 → ℚ) :
    InHull 0 (diffs A B) ↔
      (convexHull ℝ (range fun j i => (A j i : ℝ)) ∩
        convexHull ℝ (range fun j i => (B j i : ℝ))).Nonempty := by
  have h0 : (fun i => (((0 : Fin 3 → ℚ) i : ℚ) : ℝ)) = 0 := by funext i; simp
  rw [inHull_rat_iff, range_cast_diffs, hulls_meet_iff, h0]

/-! ## R8: triangle–triangle -/

/-- **The complete exact triangle–triangle test.** -/
def triTriQ (a b c p q r : QPoint3) : Bool :=
  decide (InHull 0 (diffs ![qvec a, qvec b, qvec c] ![qvec p, qvec q, qvec r]))

/-- **R8, soundness and completeness.** -/
theorem triTriQ_iff (a b c p q r : QPoint3) :
    triTriQ a b c p q r = true ↔
      TrianglesIntersect a.toPoint3D b.toPoint3D c.toPoint3D p.toPoint3D q.toPoint3D r.toPoint3D := by
  rw [triTriQ, decide_eq_true_iff, inHull_diffs_rat_iff, TrianglesIntersect, convexHull_inter_vec,
    image_triple_vec, image_triple_vec]
  have e : ∀ x y z : QPoint3,
      (fun j i => ((![qvec x, qvec y, qvec z] : Fin 3 → Fin 3 → ℚ) j i : ℝ)) =
        ![vecEquiv x.toPoint3D, vecEquiv y.toPoint3D, vecEquiv z.toPoint3D] := by
    intro x y z; funext j; fin_cases j <;> simp [← cast_qvec]
  rw [e, e]

/-! ## R9: ray–triangle -/

section Ray

open RealInnerProductSpace

/-- The truncation parameter: no hit can occur beyond it. -/
noncomputable def rayReach (o d a b c : Point3D) : ℝ :=
  max 0 (max (max ⟪a - o, d⟫ ⟪b - o, d⟫) ⟪c - o, d⟫) / ⟪d, d⟫

theorem rayReach_nonneg (o d a b c : Point3D) : 0 ≤ rayReach o d a b c :=
  div_nonneg (le_max_left _ _) real_inner_self_nonneg

/-- On the triangle, `⟨x − o, d⟩` is at most its maximum over the vertices. -/
theorem inner_le_of_mem {o d a b c x : Point3D} (hx : x ∈ convexHull ℝ ({a, b, c} : Set Point3D)) :
    ⟪x - o, d⟫ ≤ max (max ⟪a - o, d⟫ ⟪b - o, d⟫) ⟪c - o, d⟫ := by
  set M := max (max ⟪a - o, d⟫ ⟪b - o, d⟫) ⟪c - o, d⟫
  have hconv : Convex ℝ {y : Point3D | ⟪y, d⟫ ≤ M + ⟪o, d⟫} :=
    convex_halfSpace_le ⟨fun y z => inner_add_left y z d, fun r y => real_inner_smul_left y d r⟩ _
  have hsub : ({a, b, c} : Set Point3D) ⊆ {y | ⟪y, d⟫ ≤ M + ⟪o, d⟫} := by
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    simp only [mem_ofPred_eq]
    rcases hy with rfl | rfl | rfl
    · have : ⟪y - o, d⟫ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      rw [inner_sub_left] at this; linarith
    · have : ⟪y - o, d⟫ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      rw [inner_sub_left] at this; linarith
    · have : ⟪y - o, d⟫ ≤ M := le_max_right _ _
      rw [inner_sub_left] at this; linarith
  have := convexHull_min hsub hconv hx
  simp only [mem_ofPred_eq] at this
  rw [inner_sub_left]; linarith

/-- **Truncation**: the ray meets the triangle iff the segment `[o, o + L d]`
does. -/
theorem rayHits_iff_segment (o d a b c : Point3D) :
    RayHitsTriangle o d a b c ↔
      (segment ℝ o (o + rayReach o d a b c • d) ∩ convexHull ℝ ({a, b, c} : Set Point3D)).Nonempty := by
  set L := rayReach o d a b c
  have hL := rayReach_nonneg o d a b c
  constructor
  · rintro ⟨t, ht, hx⟩
    by_cases hd : d = 0
    · subst hd
      exact ⟨o, left_mem_segment ℝ _ _, by simpa using hx⟩
    have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr hd
    have hle := inner_le_of_mem (o := o) (d := d) hx
    have htd : ⟪o + t • d - o, d⟫ = t * ⟪d, d⟫ := by
      rw [add_sub_cancel_left, real_inner_smul_left]
    have htL : t ≤ L := by
      rw [htd] at hle
      simp only [L, rayReach]
      rw [le_div_iff₀ hdd]
      exact hle.trans (le_max_right _ _)
    refine ⟨o + t • d, ?_, hx⟩
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · have : t = 0 := le_antisymm (hL0 ▸ htL) ht
      subst this; simpa using left_mem_segment ℝ o (o + L • d)
    · refine ⟨1 - t / L, t / L, by rw [sub_nonneg, div_le_one hLpos]; exact htL,
        div_nonneg ht hL, by ring, ?_⟩
      rw [smul_add, ← add_assoc, ← add_smul, smul_smul, div_mul_cancel₀ t hLpos.ne']
      simp
  · rintro ⟨x, ⟨α, β, hα, hβ, hαβ, rfl⟩, hx⟩
    refine ⟨β * L, mul_nonneg hβ hL, ?_⟩
    convert hx using 1
    rw [smul_add, ← add_assoc, ← add_smul, hαβ, one_smul, smul_smul]

/-- **The zero direction**: the ray is the single point `o`. -/
theorem rayHits_zero_iff (o a b c : Point3D) :
    RayHitsTriangle o 0 a b c ↔ o ∈ convexHull ℝ ({a, b, c} : Set Point3D) := by
  constructor
  · rintro ⟨t, -, h⟩; simpa using h
  · intro h; exact ⟨0, le_rfl, by simpa using h⟩

/-- The hit parameters. -/
def hitSet (o d a b c : Point3D) : Set ℝ :=
  {t | 0 ≤ t ∧ o + t • d ∈ convexHull ℝ ({a, b, c} : Set Point3D)}

theorem hitSet_convex (o d a b c : Point3D) : Convex ℝ (hitSet o d a b c) := by
  intro s hs t ht α β hα hβ hαβ
  refine ⟨by have := hs.1; have := ht.1; positivity, ?_⟩
  have := (convex_convexHull ℝ ({a, b, c} : Set Point3D)) hs.2 ht.2 hα hβ hαβ
  convert this using 1
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ, one_smul, smul_smul, smul_smul,
    ← add_smul]
  simp [smul_eq_mul]

theorem hitSet_isClosed (o d a b c : Point3D) : IsClosed (hitSet o d a b c) := by
  have hK : IsClosed (convexHull ℝ ({a, b, c} : Set Point3D)) :=
    ((toFinite _).isCompact_convexHull ℝ).isClosed
  exact isClosed_Ici.inter (hK.preimage (by fun_prop))

/-- For a nonzero direction the hit parameters lie in `[0, L]`. -/
theorem hitSet_subset_Icc {o d a b c : Point3D} (hd : d ≠ 0) :
    hitSet o d a b c ⊆ Icc 0 (rayReach o d a b c) := by
  rintro t ⟨ht, hx⟩
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr hd
  have hle := inner_le_of_mem (o := o) (d := d) hx
  rw [add_sub_cancel_left, real_inner_smul_left] at hle
  refine ⟨ht, ?_⟩
  simp only [rayReach]
  rw [le_div_iff₀ hdd]
  exact hle.trans (le_max_right _ _)

/-- **A first hit exists exactly when the ray meets the triangle.** -/
theorem exists_first_hit (o d a b c : Point3D) :
    RayHitsTriangle o d a b c ↔
      ∃ t ∈ hitSet o d a b c, ∀ s ∈ hitSet o d a b c, t ≤ s := by
  constructor
  · rintro ⟨t, ht, hx⟩
    have hne : (hitSet o d a b c).Nonempty := ⟨t, ht, hx⟩
    have hbdd : BddBelow (hitSet o d a b c) := ⟨0, fun s hs => hs.1⟩
    exact ⟨sInf (hitSet o d a b c), (hitSet_isClosed o d a b c).csInf_mem hne hbdd,
      fun s hs => csInf_le hbdd hs⟩
  · rintro ⟨t, ⟨ht, hx⟩, -⟩; exact ⟨t, ht, hx⟩

end Ray

/-! ## R9: the rational test -/

/-- The truncation parameter over `ℚ`. -/
def rayReachQ (o d a b c : Fin 3 → ℚ) : ℚ :=
  max 0 (max (max ((a - o) ⬝ᵥ d) ((b - o) ⬝ᵥ d)) ((c - o) ⬝ᵥ d)) / (d ⬝ᵥ d)

/-- **The complete exact ray–triangle test.** -/
def rayTriQ (o d a b c : QPoint3) : Bool :=
  decide (InHull 0 (diffs ![qvec o, qvec o + rayReachQ (qvec o) (qvec d) (qvec a) (qvec b) (qvec c) • qvec d]
    ![qvec a, qvec b, qvec c]))

theorem inner_eq_qvec (p q : QPoint3) :
    inner ℝ p.toPoint3D q.toPoint3D = ((qvec p ⬝ᵥ qvec q : ℚ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [qvec, dotProduct, Fin.sum_univ_three, QPoint3.toPoint3D, Point3D.mk, mul_comm]

theorem rayReachQ_cast (o d a b c : QPoint3) :
    (rayReachQ (qvec o) (qvec d) (qvec a) (qvec b) (qvec c) : ℝ) =
      rayReach o.toPoint3D d.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D := by
  have hsub : ∀ p q : QPoint3, p.toPoint3D - q.toPoint3D = (⟨p.x - q.x, p.y - q.y, p.z - q.z⟩ : QPoint3).toPoint3D := by
    intro p q
    ext <;> simp [QPoint3.toPoint3D]
  have hq : ∀ p q : QPoint3, qvec p - qvec q = qvec ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩ := by
    intro p q; ext i; fin_cases i <;> simp [qvec]
  simp only [rayReachQ, rayReach, hsub, inner_eq_qvec, hq, Rat.cast_div, Rat.cast_max, Rat.cast_zero]

/-- **R9, soundness and completeness.** -/
theorem rayTriQ_iff (o d a b c : QPoint3) :
    rayTriQ o d a b c = true ↔
      RayHitsTriangle o.toPoint3D d.toPoint3D a.toPoint3D b.toPoint3D c.toPoint3D := by
  rw [rayTriQ, decide_eq_true_iff, inHull_diffs_rat_iff, rayHits_iff_segment, ← convexHull_pair,
    convexHull_inter_vec, image_pair_vec, image_triple_vec, ← rayReachQ_cast]
  have e3 : (fun j i => ((![qvec a, qvec b, qvec c] : Fin 3 → Fin 3 → ℚ) j i : ℝ)) =
      ![vecEquiv a.toPoint3D, vecEquiv b.toPoint3D, vecEquiv c.toPoint3D] := by
    funext j; fin_cases j <;> simp [← cast_qvec]
  have e2 : (fun j i => ((![qvec o, qvec o + rayReachQ (qvec o) (qvec d) (qvec a) (qvec b) (qvec c) •
      qvec d] : Fin 2 → Fin 3 → ℚ) j i : ℝ)) =
      ![vecEquiv o.toPoint3D, vecEquiv (o.toPoint3D +
        (rayReachQ (qvec o) (qvec d) (qvec a) (qvec b) (qvec c) : ℝ) • d.toPoint3D)] := by
    funext j; fin_cases j
    · simp [← cast_qvec]
    · simp [← cast_qvec]; rfl
  rw [e2, e3]

end ComputationalGeometry
