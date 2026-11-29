import LeanComputationalGeometry.Space3D.Tetrahedron
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of a tetrahedron is `|orient3d| / 6`

The Lebesgue measure of the closed tetrahedron `conv {a, b, c, d}` is
`|orient3d a b c d| / 6 = |signedVolume a b c d|` (`volume_tetrahedron`).

Proof. In `Fin 3 → ℝ`:

1. the unit cube is the union of the six *ordered simplices*
   `{0 ≤ p σ₀ ≤ p σ₁ ≤ p σ₂ ≤ 1}`, one per permutation `σ` (`cube_eq_iUnion`);
2. they overlap only on the planes `p i = p j`, which are null
   (`aedisjoint_ord`), and permuting coordinates preserves volume, so each has
   volume `1/6` (`volume_ord_one`);
3. the ordered simplex is the image of the standard simplex
   `{q ≥ 0, q₀ + q₁ + q₂ ≤ 1}` under a linear map of determinant `1`
   (`ord_one_eq_image`), so the standard simplex has volume `1/6`
   (`volume_stdSimplexV`);
4. in `Point3D` the tetrahedron is the image of the standard simplex under
   `x ↦ a + L x`, `L` with columns `b − a, c − a, d − a` and determinant
   `orient3d a b c d`.
-/

namespace ComputationalGeometry

open MeasureTheory Set

/-! ## Ordered simplices in `Fin 3 → ℝ` -/

/-- The ordered simplex of a permutation. -/
def ordSimplex (σ : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ p (σ 0) ∧ p (σ 0) ≤ p (σ 1) ∧ p (σ 1) ≤ p (σ 2) ∧ p (σ 2) ≤ 1}

/-- The unit cube. -/
def cubeV : Set (Fin 3 → ℝ) := Icc 0 1

theorem measurableSet_ordSimplex (σ : Equiv.Perm (Fin 3)) : MeasurableSet (ordSimplex σ) := by
  have : IsClosed (ordSimplex σ) := by
    change IsClosed ({p : Fin 3 → ℝ | 0 ≤ p (σ 0)} ∩ ({p | p (σ 0) ≤ p (σ 1)} ∩
      ({p | p (σ 1) ≤ p (σ 2)} ∩ {p | p (σ 2) ≤ 1})))
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
  exact this.measurableSet

theorem volume_cubeV : volume cubeV = 1 := by
  rw [cubeV, Real.volume_Icc_pi]; simp

/-- Permuting coordinates maps ordered simplices onto each other and keeps
volume. -/
theorem volume_ordSimplex (σ : Equiv.Perm (Fin 3)) : volume (ordSimplex σ) = volume (ordSimplex 1) := by
  have hmp := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have : ordSimplex σ = (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)) ⁻¹' ordSimplex 1 := by
    ext p
    simp [ordSimplex, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
  rw [this, hmp.measure_preimage (measurableSet_ordSimplex 1).nullMeasurableSet]

/-- A point with three distinct coordinates lies in at most one ordered
simplex. -/
theorem ord_unique {p : Fin 3 → ℝ} (h01 : p 0 ≠ p 1) (h02 : p 0 ≠ p 2) (h12 : p 1 ≠ p 2)
    {σ τ : Equiv.Perm (Fin 3)} (hσ : p ∈ ordSimplex σ) (hτ : p ∈ ordSimplex τ) : σ = τ := by
  have hinj : ∀ i j, p i = p j → i = j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨-, s1, s2, -⟩ := hσ
  obtain ⟨-, t1, t2, -⟩ := hτ
  have cover : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 3), i = π 0 ∨ i = π 1 ∨ i = π 2 := by
    intro π i
    obtain ⟨k, rfl⟩ := π.surjective i
    fin_cases k <;> simp
  -- minima and maxima coincide
  have hmin : ∀ (π : Equiv.Perm (Fin 3)), p (π 0) ≤ p (π 1) → p (π 1) ≤ p (π 2) → ∀ i, p (π 0) ≤ p i := by
    intro π a b i
    rcases cover π i with rfl | rfl | rfl <;> linarith
  have hmax : ∀ (π : Equiv.Perm (Fin 3)), p (π 0) ≤ p (π 1) → p (π 1) ≤ p (π 2) → ∀ i, p i ≤ p (π 2) := by
    intro π a b i
    rcases cover π i with rfl | rfl | rfl <;> linarith
  have e0 : σ 0 = τ 0 := hinj _ _ (le_antisymm (hmin σ s1 s2 _) (hmin τ t1 t2 _))
  have e2 : σ 2 = τ 2 := hinj _ _ (le_antisymm (hmax τ t1 t2 _) (hmax σ s1 s2 _))
  have e1 : σ 1 = τ 1 := by
    rcases cover τ (σ 1) with h | h | h
    · exact absurd (σ.injective (h.trans e0.symm)) (by decide)
    · exact h
    · exact absurd (σ.injective (h.trans e2.symm)) (by decide)
  ext i; fin_cases i <;> simp [e0, e1, e2]

/-- The coincidence planes `p i = p j` are null. -/
theorem volume_coord_eq {i j : Fin 3} (hij : i ≠ j) : volume {p : Fin 3 → ℝ | p i = p j} = 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have : {p : Fin 3 → ℝ | p i = p j} = (LinearMap.ker f : Set (Fin 3 → ℝ)) := by
    ext p; simp [f, sub_eq_zero]
  rw [this]
  refine Measure.addHaar_submodule volume _ fun h => ?_
  have : Pi.single i 1 ∈ LinearMap.ker f := h ▸ Submodule.mem_top
  simp [f, hij.symm] at this

theorem aedisjoint_ord {σ τ : Equiv.Perm (Fin 3)} (h : σ ≠ τ) :
    AEDisjoint volume (ordSimplex σ) (ordSimplex τ) := by
  refine measure_mono_null (t := {p : Fin 3 → ℝ | p 0 = p 1} ∪ {p | p 0 = p 2} ∪ {p | p 1 = p 2})
    ?_ ?_
  · intro p hp
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or] at hn
    exact h (ord_unique hn.1.1 hn.1.2 hn.2 hp.1 hp.2)
  · exact measure_union_null (measure_union_null (volume_coord_eq (by decide))
      (volume_coord_eq (by decide))) (volume_coord_eq (by decide))

/-- A permutation from its values. -/
noncomputable def permOf (f : Fin 3 → Fin 3) (hf : Function.Bijective f) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective f hf

/-- **The cube is the union of the six ordered simplices.** -/
theorem cube_eq_iUnion : cubeV = ⋃ σ : Equiv.Perm (Fin 3), ordSimplex σ := by
  ext p
  simp only [cubeV, mem_Icc, mem_iUnion, ordSimplex, mem_ofPred_eq, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  constructor
  · rintro ⟨h0, h1⟩
    have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
    have b0 := h1 0; have b1 := h1 1; have b2 := h1 2
    rcases le_total (p 0) (p 1) with c01 | c01 <;> rcases le_total (p 0) (p 2) with c02 | c02 <;>
      rcases le_total (p 1) (p 2) with c12 | c12 <;>
      first
      | (refine ⟨permOf ![0, 1, 2] (by decide), ?_⟩
         simp only [permOf, Equiv.ofBijective_apply]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (refine ⟨permOf ![0, 2, 1] (by decide), ?_⟩
         simp only [permOf, Equiv.ofBijective_apply]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (refine ⟨permOf ![1, 0, 2] (by decide), ?_⟩
         simp only [permOf, Equiv.ofBijective_apply]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (refine ⟨permOf ![1, 2, 0] (by decide), ?_⟩
         simp only [permOf, Equiv.ofBijective_apply]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (refine ⟨permOf ![2, 0, 1] (by decide), ?_⟩
         simp only [permOf, Equiv.ofBijective_apply]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (refine ⟨permOf ![2, 1, 0] (by decide), ?_⟩
         simp only [permOf, Equiv.ofBijective_apply]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · rintro ⟨σ, h0, h1, h2, h3⟩
    have cover : ∀ i, i = σ 0 ∨ i = σ 1 ∨ i = σ 2 := by
      intro i
      obtain ⟨k, rfl⟩ := σ.surjective i
      fin_cases k <;> simp
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> rcases cover i with rfl | rfl | rfl <;> linarith

/-- **Each ordered simplex has volume `1/6`.** -/
theorem volume_ord_one : volume (ordSimplex 1) = 1 / 6 := by
  have hsum : volume (⋃ σ : Equiv.Perm (Fin 3), ordSimplex σ) = ∑ σ : Equiv.Perm (Fin 3), volume (ordSimplex σ) := by
    have e : (⋃ σ : Equiv.Perm (Fin 3), ordSimplex σ) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), ordSimplex σ := by simp
    rw [e]
    exact measure_biUnion_finset₀ (fun σ _ τ _ h => aedisjoint_ord h)
      (fun σ _ => (measurableSet_ordSimplex σ).nullMeasurableSet)
  rw [← cube_eq_iUnion, volume_cubeV] at hsum
  simp only [volume_ordSimplex, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hsum
  norm_num at hsum
  rw [hsum]
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ## The standard simplex -/

/-- The standard simplex in `Fin 3 → ℝ`. -/
def stdSimplexV : Set (Fin 3 → ℝ) := {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ q 0 + q 1 + q 2 ≤ 1}

/-- The partial-sum map `q ↦ (q₀, q₀ + q₁, q₀ + q₁ + q₂)`. -/
def partialSums : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' !![1, 0, 0; 1, 1, 0; 1, 1, 1]

theorem partialSums_apply (q : Fin 3 → ℝ) :
    partialSums q = ![q 0, q 0 + q 1, q 0 + q 1 + q 2] := by
  ext i; fin_cases i <;> simp [partialSums, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem ord_one_eq_image : ordSimplex 1 = partialSums '' stdSimplexV := by
  ext p
  simp only [ordSimplex, Equiv.Perm.coe_one, id, mem_ofPred_eq, mem_image, stdSimplexV]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨![p 0, p 1 - p 0, p 2 - p 1], ⟨by simpa, by simp; linarith, by simp; linarith,
      by simp; linarith⟩, ?_⟩
    rw [partialSums_apply]; ext i; fin_cases i <;> simp
  · rintro ⟨q, ⟨q0, q1, q2, q3⟩, rfl⟩
    rw [partialSums_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨q0, by linarith, by linarith, by linarith⟩

theorem measurableSet_stdSimplexV : MeasurableSet stdSimplexV := by
  have : IsClosed stdSimplexV := by
    change IsClosed ({q : Fin 3 → ℝ | 0 ≤ q 0} ∩ ({q | 0 ≤ q 1} ∩ ({q | 0 ≤ q 2} ∩ {q | q 0 + q 1 + q 2 ≤ 1})))
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
  exact this.measurableSet

theorem volume_stdSimplexV : volume stdSimplexV = 1 / 6 := by
  have h := Measure.addHaar_image_linearMap volume partialSums stdSimplexV
  rw [← ord_one_eq_image, volume_ord_one] at h
  have hdet : LinearMap.det partialSums = 1 := by
    simp [partialSums, LinearMap.det_toLin', Matrix.det_fin_three]
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h.symm

/-! ## Tetrahedra in `Point3D` -/

open Point3D

/-- The standard tetrahedron `conv {0, e₁, e₂, e₃}`. -/
noncomputable def stdTetra : Set Point3D :=
  convexHull ℝ {0, Point3D.mk 1 0 0, Point3D.mk 0 1 0, Point3D.mk 0 0 1}

theorem stdTetra_eq : stdTetra = WithLp.ofLp ⁻¹' stdSimplexV := by
  have h : 0 < orient3d 0 (Point3D.mk 1 0 0) (Point3D.mk 0 1 0) (Point3D.mk 0 0 1) := by
    simp [orient3d_def]
  ext p
  rw [stdTetra, mem_convexHull_iff_tetraContainsTest h]
  simp only [TetraContainsTest, orient3d_def, stdSimplexV, mem_preimage, mem_ofPred_eq, x_mk, y_mk,
    z_mk, x_zero, y_zero, z_zero]
  simp only [Point3D.x, Point3D.y, Point3D.z]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem volume_stdTetra : volume stdTetra = 1 / 6 := by
  rw [stdTetra_eq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (measurableSet_stdSimplexV).nullMeasurableSet, volume_stdSimplexV]

/-- The linear map `p ↦ p.x • u + p.y • v + p.z • w`. -/
noncomputable def tripleLin (u v w : Point3D) : Point3D →ₗ[ℝ] Point3D where
  toFun p := p.x • u + p.y • v + p.z • w
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

@[simp] theorem tripleLin_apply (u v w p : Point3D) : tripleLin u v w p = p.x • u + p.y • v + p.z • w :=
  rfl

theorem det_tripleLin (a b c d : Point3D) :
    LinearMap.det (tripleLin (b - a) (c - a) (d - a)) = orient3d a b c d := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three,
    orient3d_def]
  simp [LinearMap.toMatrix_apply, tripleLin, Point3D.x, Point3D.y, Point3D.z]
  ring

/-- **The volume of a tetrahedron is `|orient3d a b c d| / 6`.** -/
theorem volume_tetrahedron (a b c d : Point3D) :
    volume (convexHull ℝ ({a, b, c, d} : Set Point3D)) = ENNReal.ofReal (|orient3d a b c d| / 6) := by
  let L := tripleLin (b - a) (c - a) (d - a)
  have himg : convexHull ℝ ({a, b, c, d} : Set Point3D) = (fun q => a + q) '' (L '' stdTetra) := by
    let f : Point3D →ᵃ[ℝ] Point3D := L.toAffineMap + AffineMap.const ℝ Point3D a
    have hf : ∀ q, f q = a + L q := fun q => by simp [f, add_comm]
    have : (fun q => a + q) '' (L '' stdTetra) = f '' stdTetra := by
      rw [image_image]; exact image_congr fun q _ => (hf q).symm
    rw [this, stdTetra, AffineMap.image_convexHull]
    congr 1
    simp only [image_insert_eq, image_singleton, hf]
    simp [L]
  rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, det_tripleLin,
    volume_stdTetra]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div, div_eq_mul_inv]

/-- **`|signedVolume|` is the Lebesgue measure.** -/
theorem volume_tetrahedron_signedVolume (a b c d : Point3D) :
    volume (convexHull ℝ ({a, b, c, d} : Set Point3D)) = ENNReal.ofReal |signedVolume a b c d| := by
  rw [volume_tetrahedron, signedVolume, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]

end ComputationalGeometry
