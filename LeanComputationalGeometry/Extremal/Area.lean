import LeanComputationalGeometry.Triangle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Measure

/-!
# The area of a triangle is its Lebesgue measure

`volume_toSet`: the closed triangle `T.toSet` has Lebesgue measure
`|T.signedArea2| / 2`, the area given by the orientation determinant, for
degenerate triangles too (measure 0).

The proof: the unit square is the union of the standard triangle
`(0,0), (1,0), (0,1)` and its image under `p ↦ (1,1) - p`, which overlap on
the diagonal, a line of measure zero, so the standard triangle has measure
`1/2`. Every nondegenerate triangle is the image of the standard one under an
affine map whose linear part has determinant `orient a b c`.
-/

namespace ComputationalGeometry

open MeasureTheory Set Point2D

/-- The closed unit square `[0, 1]²`. -/
def unitSquareSet : Set Point2D := {p | 0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1}

theorem volume_unitSquareSet : volume unitSquareSet = 1 := by
  have : unitSquareSet = (WithLp.ofLp) ⁻¹' (Icc (0 : Fin 2 → ℝ) 1) := by
    ext p
    simp only [unitSquareSet, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Point2D.x, Point2D.y, Pi.zero_apply, Pi.one_apply]
    tauto
  rw [this, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- The standard triangle `(0, 0), (1, 0), (0, 1)`. -/
noncomputable def stdTriangle : Triangle := ⟨0, mk 1 0, mk 0 1⟩

theorem stdTriangle_isCCW : stdTriangle.IsCCW := by
  simp [Triangle.IsCCW, Triangle.signedArea2, stdTriangle, orient_def]

theorem stdTriangle_toSet :
    stdTriangle.toSet = {p : Point2D | 0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + p.y ≤ 1} := by
  rw [Triangle.toSet_eq_containsTest stdTriangle_isCCW]
  ext p
  simp only [Triangle.ContainsTest, stdTriangle, orient_def, mem_ofPred_eq, x_mk, y_mk, x_zero,
    y_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The half turn about `(1/2, 1/2)`. -/
noncomputable def halfTurn (p : Point2D) : Point2D := mk 1 1 - p

theorem volume_image_halfTurn (s : Set Point2D) : volume (halfTurn '' s) = volume s := by
  have h1 : halfTurn '' s =
      (fun q => mk 1 1 + q) '' (((-1 : ℝ) • LinearMap.id : Point2D →ₗ[ℝ] Point2D) '' s) := by
    rw [image_image]
    refine image_congr fun p _ => ?_
    simp [halfTurn, sub_eq_add_neg]
  rw [h1, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  simp

/-- The diagonal `x + y = 1` has measure zero. -/
theorem volume_antidiagonal : volume {p : Point2D | p.x + p.y = 1} = 0 := by
  refine measure_mono_null (t := (line[ℝ, mk 1 0, mk 0 1] : Set Point2D)) ?_
    (Measure.addHaar_affineSubspace _ _ ?_)
  · intro p hp
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨p.y, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply_module]
    linarith [show p.x + p.y = 1 from hp]
  · intro htop
    have : (0 : Point2D) ∈ line[ℝ, mk 1 0, mk 0 1] := by rw [htop]; trivial
    obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp this
    have hx := congrArg Point2D.x hr
    have hy := congrArg Point2D.y hr
    simp [AffineMap.lineMap_apply_module] at hx hy
    linarith

theorem volume_stdTriangle : volume stdTriangle.toSet = 1 / 2 := by
  set S := stdTriangle.toSet
  have hS : MeasurableSet (halfTurn '' S) := by
    have : halfTurn '' S = {p : Point2D | p.x ≤ 1 ∧ p.y ≤ 1 ∧ 1 ≤ p.x + p.y} := by
      ext p
      simp only [S, stdTriangle_toSet, mem_image, mem_ofPred_eq, halfTurn]
      constructor
      · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩; simp; refine ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨mk 1 1 - p, by simp; refine ⟨by linarith, by linarith, by linarith⟩, by simp⟩
    rw [this]
    exact (measurableSet_le continuous_x.measurable measurable_const).inter
      ((measurableSet_le continuous_y.measurable measurable_const).inter
        (measurableSet_le measurable_const (continuous_x.add continuous_y).measurable))
  have hunion : S ∪ halfTurn '' S = unitSquareSet := by
    ext p
    simp only [S, stdTriangle_toSet, mem_union, mem_image, mem_ofPred_eq, halfTurn, unitSquareSet]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨q, ⟨h1, h2, h3⟩, rfl⟩)
      · refine ⟨h1, by linarith, h2, by linarith⟩
      · simp; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h : p.x + p.y ≤ 1
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨mk 1 1 - p, by simp; refine ⟨by linarith, by linarith, by linarith⟩, by simp⟩
  have hinter : S ∩ halfTurn '' S ⊆ {p : Point2D | p.x + p.y = 1} := by
    rintro p ⟨hp, q, hq, rfl⟩
    simp only [S, stdTriangle_toSet, mem_ofPred_eq, halfTurn] at hp hq ⊢
    simp at hp ⊢
    linarith [hq.2.2, hp.2.2]
  have key := measure_union_add_inter (μ := volume) S hS
  rw [hunion, volume_unitSquareSet, measure_mono_null hinter volume_antidiagonal, add_zero,
    volume_image_halfTurn] at key
  -- 1 = 2 · volume S
  have hfin : volume S ≠ ⊤ := by
    intro h; rw [h] at key; simp at key
  rw [← ENNReal.ofReal_toReal hfin] at key ⊢
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at key
  have : (volume S).toReal = 1 / 2 := by
    have := congrArg ENNReal.toReal key
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The linear map `p ↦ p.x • u + p.y • v`, sending `(1, 0)` to `u` and `(0, 1)` to `v`. -/
noncomputable def pairLin (u v : Point2D) : Point2D →ₗ[ℝ] Point2D where
  toFun p := p.x • u + p.y • v
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

@[simp] theorem pairLin_apply (u v p : Point2D) : pairLin u v p = p.x • u + p.y • v := rfl

theorem det_pairLin (u v : Point2D) : LinearMap.det (pairLin u v) = cross u v := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, pairLin, cross, Point2D.x, Point2D.y]
  ring

/-- **The area of a triangle is its Lebesgue measure**, `|orient a b c| / 2`. -/
theorem volume_toSet (T : Triangle) :
    volume T.toSet = ENNReal.ofReal (|T.signedArea2| / 2) := by
  let L := pairLin (T.b - T.a) (T.c - T.a)
  have himg : T.toSet = (fun q => T.a + q) '' (L '' stdTriangle.toSet) := by
    let f : Point2D →ᵃ[ℝ] Point2D := L.toAffineMap + AffineMap.const ℝ Point2D T.a
    have hf : ∀ q, f q = T.a + L q := fun q => by simp [f, add_comm]
    have : (fun q => T.a + q) '' (L '' stdTriangle.toSet) = f '' stdTriangle.toSet := by
      rw [image_image]; exact image_congr fun q _ => (hf q).symm
    rw [this, Triangle.toSet, Triangle.toSet, AffineMap.image_convexHull]
    congr 1
    simp only [stdTriangle, image_insert_eq, image_singleton, hf]
    simp [L]
  rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, det_pairLin,
    volume_stdTriangle, Triangle.signedArea2, orient]
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, one_div, div_eq_mul_inv]

/-- A convex set has the measure of its interior: its frontier is null. -/
theorem volume_interior_of_convex {s : Set Point2D} (hs : Convex ℝ s) :
    volume (interior s) = volume s := by
  refine le_antisymm (measure_mono interior_subset) ?_
  calc volume s ≤ volume (interior s ∪ frontier s) :=
        measure_mono fun p hp => by
          by_cases hi : p ∈ interior s
          · exact Or.inl hi
          · exact Or.inr ⟨subset_closure hp, hi⟩
    _ ≤ volume (interior s) + volume (frontier s) := measure_union_le _ _
    _ = volume (interior s) := by rw [hs.addHaar_frontier (μ := volume), add_zero]

/-- **Area additivity.** Triangles contained in `K` with pairwise disjoint
interiors have total area at most the measure of `K`. Boundaries may be
shared, and degenerate triangles (area 0) are allowed. -/
theorem sum_volume_le {ι : Type*} (s : Finset ι) (T : ι → Triangle) {K : Set Point2D}
    (hK : ∀ i ∈ s, (T i).toSet ⊆ K)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => interior (T i).toSet) :
    ∑ i ∈ s, volume (T i).toSet ≤ volume K := by
  have hconv : ∀ i, Convex ℝ (T i).toSet := fun i => convex_convexHull ℝ _
  calc ∑ i ∈ s, volume (T i).toSet = ∑ i ∈ s, volume (interior (T i).toSet) :=
        Finset.sum_congr rfl fun i _ => (volume_interior_of_convex (hconv i)).symm
    _ = volume (⋃ i ∈ s, interior (T i).toSet) :=
        (measure_biUnion_finset hdisj fun i _ => isOpen_interior.measurableSet).symm
    _ ≤ volume K := measure_mono (iUnion₂_subset fun i hi => interior_subset.trans (hK i hi))

/-- The same in real numbers: the areas `|signedArea2| / 2` add up to at most
the measure of `K`, when that is finite. -/
theorem sum_area_le {ι : Type*} (s : Finset ι) (T : ι → Triangle) {K : Set Point2D}
    (hfin : volume K ≠ ⊤) (hK : ∀ i ∈ s, (T i).toSet ⊆ K)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => interior (T i).toSet) :
    ∑ i ∈ s, |(T i).signedArea2| / 2 ≤ (volume K).toReal := by
  have h := sum_volume_le s T hK hdisj
  simp_rw [volume_toSet] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

/-- **Averaging.** Among `m ≥ 1` triangles in `K` with disjoint interiors, one
has area at most `volume K / m`. -/
theorem exists_area_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (T : ι → Triangle)
    {K : Set Point2D} (hfin : volume K ≠ ⊤) (hK : ∀ i ∈ s, (T i).toSet ⊆ K)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => interior (T i).toSet) :
    ∃ i ∈ s, |(T i).signedArea2| / 2 ≤ (volume K).toReal / s.card := by
  have h := sum_area_le s T hfin hK hdisj
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  by_contra! hlt
  have : (volume K).toReal < ∑ i ∈ s, |(T i).signedArea2| / 2 := by
    calc (volume K).toReal = ∑ _i ∈ s, (volume K).toReal / s.card := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ < ∑ i ∈ s, |(T i).signedArea2| / 2 := Finset.sum_lt_sum_of_nonempty hs hlt
  linarith

end ComputationalGeometry
