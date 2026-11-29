import LeanComputationalGeometry.Space3D.Camera

/-!
# Unit quaternions and rotations

For a quaternion `q = w + x i + y j + z k` the matrix `quatRot q` is the
homogeneous rotation formula (`w² + x² − y² − z²` on the diagonal, …).

* **It is conjugation**: for a pure quaternion `v`, the vector part of
  `q v q̄` is `quatRot q v` (`quatRot_mulVec`).
* **Multiplicative**: `quatRot (p q) = quatRot p * quatRot q`, `quatRot 1 = 1`,
  `quatRot q̄ = (quatRot q)ᵀ` (`quatRot_mul`, `quatRot_one`, `quatRot_star`).
* **Orthogonality and orientation**: `(quatRot q)ᵀ quatRot q = |q|⁴ I` and
  `det (quatRot q) = |q|⁶` (`quatRot_transpose_mul`, `det_quatRot`); for a
  unit quaternion `quatRot q ∈ SO(3)` (`quatRot_mem_SO3`), so `q ↦ quatRot q` is a
  monoid homomorphism from unit quaternions to `SO(3)` (`unitRot`).
* **Kernel**: for a unit quaternion, `quatRot q = I` iff `q = ±1`
  (`quatRot_eq_one_iff`).
* **Fibres are exactly `{q, −q}`**: for unit `p, q`, `quatRot p = quatRot q` iff
  `p = q` or `p = −q` (`quatRot_eq_iff`). This upgrades
  `quaternion_double_cover` (which only says `q` and `−q` act alike).

Not proved here: **surjectivity** onto `SO(3)` (every rotation comes from a
unit quaternion). The map is a two-to-one homomorphism onto its image; that
the image is all of `SO(3)` is the remaining part of the double cover.
-/

namespace ComputationalGeometry.Camera

open Matrix Quaternion

/-- The rotation matrix of a quaternion (homogeneous form). -/
def quatRot (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

/-- The pure quaternion of a vector. -/
def pureQ (v : Vec3) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

/-- The vector part of a quaternion. -/
def vecPart (q : ℍ[ℝ]) : Vec3 := ![q.imI, q.imJ, q.imK]

/-- **The matrix is conjugation by `q`** on pure quaternions. -/
theorem quatRot_mulVec (q : ℍ[ℝ]) (v : Vec3) :
    vecPart (q * pureQ v * star q) = quatRot q *ᵥ v := by
  ext i; fin_cases i <;>
    simp [vecPart, pureQ, quatRot, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Conjugation keeps pure quaternions pure. -/
theorem re_conj_pure (q : ℍ[ℝ]) (v : Vec3) : (q * pureQ v * star q).re = 0 := by
  simp [pureQ]; ring

theorem quatRot_mul (p q : ℍ[ℝ]) : quatRot (p * q) = quatRot p * quatRot q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem quatRot_one : quatRot 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatRot]

theorem quatRot_star (q : ℍ[ℝ]) : quatRot (star q) = (quatRot q)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatRot] <;> ring

theorem quatRot_neg (q : ℍ[ℝ]) : quatRot (-q) = quatRot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatRot]

theorem quatRot_transpose_mul (q : ℍ[ℝ]) :
    (quatRot q)ᵀ * quatRot q = (normSq q) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [normSq_def']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem quatRot_mul_transpose (q : ℍ[ℝ]) :
    quatRot q * (quatRot q)ᵀ = (normSq q) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [normSq_def']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_quatRot (q : ℍ[ℝ]) : (quatRot q).det = (normSq q) ^ 3 := by
  rw [normSq_def', quatRot, det_fin_three]
  simp; ring

/-- **A unit quaternion gives a rotation.** -/
theorem quatRot_mem_SO3 {q : ℍ[ℝ]} (hq : normSq q = 1) :
    quatRot q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [det_quatRot, hq, one_pow]⟩
  rw [quatRot_transpose_mul, hq]
  simp

/-- The unit quaternions. -/
def unitQ : Submonoid ℍ[ℝ] where
  carrier := {q | normSq q = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ha, hb, one_mul]
  one_mem' := by simp

/-- **The homomorphism from unit quaternions to `SO(3)`.** -/
def unitRot : unitQ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun q := ⟨quatRot q, quatRot_mem_SO3 q.2⟩
  map_one' := by ext1; exact quatRot_one
  map_mul' p q := by ext1; exact quatRot_mul p q

/-- **Kernel**: a unit quaternion gives the identity iff it is `±1`. -/
theorem quatRot_eq_one_iff {q : ℍ[ℝ]} (hq : normSq q = 1) : quatRot q = 1 ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    rw [normSq_def'] at hq
    have e : ∀ i j, quatRot q i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h]
    have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2
    have e01 := e 0 1; have e10 := e 1 0; have e02 := e 0 2; have e20 := e 2 0
    have e12 := e 1 2; have e21 := e 2 1
    simp [quatRot] at e00 e11 e22 e01 e10 e02 e20 e12 e21
    have hJ : q.imJ = 0 := by nlinarith
    have hK : q.imK = 0 := by nlinarith
    have hI : q.imI = 0 := by nlinarith
    have hw : q.re * q.re = 1 := by nlinarith
    rcases mul_self_eq_one_iff.mp hw with h1 | h1
    · left; ext <;> simp [h1, hI, hJ, hK]
    · right; ext <;> simp [h1, hI, hJ, hK]
  · rintro (rfl | rfl)
    · exact quatRot_one
    · rw [quatRot_neg, quatRot_one]

/-- **Fibres are exactly `{q, −q}`.** -/
theorem quatRot_eq_iff {p q : ℍ[ℝ]} (hp : normSq p = 1) (hq : normSq q = 1) :
    quatRot p = quatRot q ↔ p = q ∨ p = -q := by
  constructor
  · intro h
    have hpq : normSq (p * star q) = 1 := by rw [map_mul, normSq_star, hp, hq, one_mul]
    have h1 : quatRot (p * star q) = 1 := by
      rw [quatRot_mul, quatRot_star, h]
      have := quatRot_mul_transpose q
      rw [hq, one_pow, one_smul] at this
      exact this
    have hqq : star q * q = 1 := by
      rw [star_mul_self, hq]; simp
    rcases (quatRot_eq_one_iff hpq).mp h1 with h2 | h2
    · left
      calc p = p * (star q * q) := by rw [hqq, mul_one]
        _ = (p * star q) * q := by rw [mul_assoc]
        _ = q := by rw [h2, one_mul]
    · right
      calc p = p * (star q * q) := by rw [hqq, mul_one]
        _ = (p * star q) * q := by rw [mul_assoc]
        _ = -q := by rw [h2, neg_one_mul]
  · rintro (rfl | rfl)
    · rfl
    · exact quatRot_neg q

end ComputationalGeometry.Camera
