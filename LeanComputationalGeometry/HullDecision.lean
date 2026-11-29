import Mathlib

/-!
# Deciding membership in the convex hull of finitely many points

For points `S : Fin N → (Fin n → K)` over an ordered field `K` and a point `p`,
`InHull p S` is a decidable condition, and

* **soundness and completeness**: `InHull p S ↔ p ∈ convexHull K (range S)`
  (`inHull_iff`), in every dimension `n`, with no general-position
  assumption: repeated, collinear or coplanar points are allowed;
* **exact rational computation**: for rational data the condition is the same
  over `ℚ` and over `ℝ` (`inHull_map_iff`), so `decide (InHull p S)` computed
  over `ℚ` decides real convex-hull membership (`inHull_rat_iff`).

## The procedure

By Carathéodory's theorem (Mathlib's `eq_pos_convex_span_of_mem_convexHull`)
a point of the hull is a convex combination of at most `n + 1` affinely
independent points of `S`. For every tuple `σ` of `m + 1 ≤ n + 1` indices the
procedure takes the edges `wᵢ = S(σᵢ₊₁) − S(σ₀)`, their Gram matrix `G`, and
the candidate coordinates `G⁻¹ (⟨p − S(σ₀), wᵢ⟩)ᵢ` computed with the
adjugate; it accepts when `det G ≠ 0`, the coordinates reproduce
`p − S(σ₀)` exactly, are nonnegative and sum to at most one (`InSimplex`).

* Soundness: accepted coordinates are convex weights (`InSimplex.mem`).
* Completeness: for an affinely independent tuple the edges are linearly
  independent, so `det G ≠ 0` (`gram_det_ne_zero`), and the candidate
  coordinates are the true barycentric coordinates (`coords_eq`).

The cost is exponential in `n` (all index tuples of length at most `n + 1`):
a specification-level decision procedure, not an efficient algorithm.
-/

namespace ComputationalGeometry.Hull

open Matrix Finset Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- The Gram matrix of a family of vectors. -/
def gram {k : ℕ} (w : Fin k → Fin n → K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => w i ⬝ᵥ w j

/-- Candidate coordinates of `d` in the family `w` (Cramer's rule). -/
def coords {k : ℕ} (w : Fin k → Fin n → K) (d : Fin n → K) : Fin k → K :=
  (gram w).det⁻¹ • ((gram w).adjugate *ᵥ fun i => d ⬝ᵥ w i)

/-- `p` is certified to lie in the simplex `v₀, v₀ + w₁, …`. -/
def InSimplex {k : ℕ} (v₀ p : Fin n → K) (w : Fin k → Fin n → K) : Prop :=
  (gram w).det ≠ 0 ∧ p - v₀ = ∑ i, coords w (p - v₀) i • w i ∧
    (∀ i, 0 ≤ coords w (p - v₀) i) ∧ ∑ i, coords w (p - v₀) i ≤ 1

instance {k : ℕ} (v₀ p : Fin n → K) (w : Fin k → Fin n → K) : Decidable (InSimplex v₀ p w) := by
  unfold InSimplex; infer_instance

/-- The edges of an index tuple. -/
def edges {N m : ℕ} (S : Fin N → Fin n → K) (σ : Fin (m + 1) → Fin N) : Fin m → Fin n → K :=
  fun i => S (σ i.succ) - S (σ 0)

/-- Strictly increasing index tuples of length `m + 1` starting at `lo` or later. -/
def incTuples (N : ℕ) : ℕ → (m : ℕ) → List (Fin (m + 1) → Fin N)
  | lo, 0 => ((List.finRange N).filter fun a => lo ≤ a.val).map fun a => fun _ => a
  | lo, m + 1 => ((List.finRange N).filter fun a => lo ≤ a.val).flatMap fun a =>
      (incTuples N (a.val + 1) m).map fun τ => Fin.cons a τ

/-- Every strictly increasing tuple is enumerated. -/
theorem mem_incTuples {N : ℕ} : ∀ (m lo : ℕ) (σ : Fin (m + 1) → Fin N), StrictMono σ →
    lo ≤ (σ 0).val → σ ∈ incTuples N lo m
  | 0, lo, σ, _, h0 => by
    simp only [incTuples, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨σ 0, h0, funext fun i => by rw [Fin.fin_one_eq_zero i]⟩
  | m + 1, lo, σ, hσ, h0 => by
    simp only [incTuples, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_map]
    refine ⟨σ 0, h0, Fin.tail σ, mem_incTuples m _ _ (hσ.comp (Fin.strictMono_succ)) ?_,
      Fin.cons_self_tail σ⟩
    have : σ 0 < σ 1 := hσ (show (0 : Fin (m + 2)) < 1 from Fin.zero_lt_one)
    simp only [Fin.tail]
    have h1 : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 := rfl
    rw [h1]
    exact Nat.succ_le_of_lt this

/-- **The decision condition**: some increasing tuple of at most `n + 1` points
certifies `p`. -/
def InHull {N : ℕ} (p : Fin n → K) (S : Fin N → Fin n → K) : Prop :=
  ∃ m : Fin (n + 1), ∃ σ ∈ incTuples N 0 m, InSimplex (S (σ 0)) p (edges S σ)

instance {N : ℕ} (p : Fin n → K) (S : Fin N → Fin n → K) : Decidable (InHull p S) := by
  unfold InHull; infer_instance

/-! ## Soundness -/

/-- **Accepted coordinates are convex weights.** -/
theorem InSimplex.mem {k : ℕ} {v₀ p : Fin n → K} {w : Fin k → Fin n → K} (h : InSimplex v₀ p w) :
    p ∈ convexHull K (insert v₀ (range fun i => v₀ + w i)) := by
  obtain ⟨-, hp, hnn, hle⟩ := h
  set c := coords w (p - v₀)
  let t : Option (Fin k) → K := fun o => o.elim (1 - ∑ i, c i) c
  let z : Option (Fin k) → Fin n → K := fun o => o.elim v₀ fun i => v₀ + w i
  have hmem := (convex_convexHull K (insert v₀ (range fun i => v₀ + w i))).sum_mem
    (t := Finset.univ) (w := t) (z := z)
    (fun o _ => by cases o <;> simp [t, hnn]; linarith)
    (by simp [t, Fintype.sum_option])
    (fun o _ => by
      cases o with
      | none => exact subset_convexHull K _ (mem_insert _ _)
      | some i => exact subset_convexHull K _ (mem_insert_of_mem _ ⟨i, rfl⟩))
  have : ∑ o, t o • z o = p := by
    simp only [Fintype.sum_option, t, z, Option.elim, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, sub_smul, one_smul]
    rw [← hp]; abel
  rwa [this] at hmem

/-- **Soundness of `InHull`.** -/
theorem InHull.mem {N : ℕ} {p : Fin n → K} {S : Fin N → Fin n → K} (h : InHull p S) :
    p ∈ convexHull K (range S) := by
  obtain ⟨m, σ, -, hs⟩ := h
  refine convexHull_mono ?_ hs.mem
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact ⟨_, rfl⟩
  · exact ⟨σ i.succ, by simp [edges]⟩

/-! ## Completeness -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mulVec_gram {k : ℕ} (w : Fin k → Fin n → K) (μ : Fin k → K) :
    gram w *ᵥ μ = fun i => (∑ j, μ j • w j) ⬝ᵥ w i := by
  ext i
  simp only [mulVec, gram, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Linearly independent vectors have an invertible Gram matrix.** -/
theorem gram_det_ne_zero {k : ℕ} {w : Fin k → Fin n → K} (hw : LinearIndependent K w) :
    (gram w).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hq : v ⬝ᵥ (gram w *ᵥ v) = (∑ j, v j • w j) ⬝ᵥ (∑ j, v j • w j) := by
    rw [mulVec_gram]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => by ring
  rw [hGv, dotProduct_zero, eq_comm, dotProduct_self_eq_zero] at hq
  exact hv (funext (Fintype.linearIndependent_iff.mp hw v hq))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The candidate coordinates are the true coordinates** when the Gram
matrix is invertible. -/
theorem coords_eq {k : ℕ} {w : Fin k → Fin n → K} (h : (gram w).det ≠ 0) (μ : Fin k → K) :
    coords w (∑ j, μ j • w j) = μ := by
  rw [coords, ← mulVec_gram, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul,
    inv_mul_cancel₀ h, one_smul]

/-- **Completeness of `InHull`.** -/
theorem InHull.of_mem {N : ℕ} {p : Fin n → K} {S : Fin N → Fin n → K}
    (h : p ∈ convexHull K (range S)) : InHull p S := by
  obtain ⟨ι, _, z, wt, hz, hai, hpos, hsum, hp⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hne : Nonempty ι := by
    by_contra he
    rw [not_nonempty_iff] at he
    simp at hsum
  have hcard : Fintype.card ι ≤ n + 1 := by
    have := hai.card_le_finrank_succ
    have h2 : Module.finrank K (vectorSpan K (range z)) ≤ n :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun K).le
    omega
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
  have hmn : m < n + 1 := by omega
  let e₀ : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  have hidx : ∀ j, ∃ a, S a = z (e₀ j) := fun j => hz ⟨e₀ j, rfl⟩
  let σ₀ : Fin (m + 1) → Fin N := fun j => (hidx j).choose
  have hσ₀ : ∀ j, S (σ₀ j) = z (e₀ j) := fun j => (hidx j).choose_spec
  let τ := Tuple.sort σ₀
  let e : Fin (m + 1) ≃ ι := τ.trans e₀
  let f : Fin (m + 1) → Fin n → K := z ∘ e
  have hf : AffineIndependent K f := (affineIndependent_equiv e).mpr hai
  let σ : Fin (m + 1) → Fin N := σ₀ ∘ τ
  have hσ : ∀ j, S (σ j) = f j := fun j => hσ₀ (τ j)
  have hσinj : Function.Injective σ := fun a b hab => by
    have := congrArg S hab
    rw [hσ, hσ] at this
    exact hf.injective this
  have hσmono : StrictMono σ := (Tuple.monotone_sort σ₀).strictMono_of_injective hσinj
  refine ⟨⟨m, hmn⟩, σ, mem_incTuples m 0 σ hσmono (Nat.zero_le _), ?_⟩
  have hedges : edges S σ = fun i => f i.succ - f 0 := by
    funext i; simp [edges, hσ]
  have hlin : LinearIndependent K (edges S σ) := by
    rw [hedges]
    have := (affineIndependent_iff_linearIndependent_vsub K f 0).mp hf
    exact this.comp (fun i : Fin m => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin (m + 1) // x ≠ 0}))
      (fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab))
  have hdet := gram_det_ne_zero hlin
  let lam : Fin (m + 1) → K := wt ∘ e
  let μ : Fin m → K := fun i => lam i.succ
  have hsum' : ∑ j, lam j = 1 := by
    rw [← hsum]; exact (Equiv.sum_comp e wt)
  have hp' : ∑ j, lam j • f j = p := by
    rw [← hp]; exact Equiv.sum_comp e (fun i => wt i • z i)
  have hd : p - S (σ 0) = ∑ i, μ i • edges S σ i := by
    rw [hσ, hedges, ← hp']
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, μ]
    rw [Fin.sum_univ_succ] at hsum' ⊢
    have h1 : ∑ i : Fin m, lam i.succ = 1 - lam 0 := by linarith
    rw [h1, sub_smul, one_smul]; abel
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [hd, coords_eq hdet]
  · intro i; rw [hd, coords_eq hdet]; exact (hpos _).le
  · rw [hd, coords_eq hdet]
    rw [Fin.sum_univ_succ] at hsum'
    have := hpos (e 0)
    show ∑ i : Fin m, lam i.succ ≤ 1
    have h0 : 0 < lam 0 := this
    linarith

/-- **`InHull` decides convex-hull membership.** -/
theorem inHull_iff {N : ℕ} (p : Fin n → K) (S : Fin N → Fin n → K) :
    InHull p S ↔ p ∈ convexHull K (range S) := ⟨InHull.mem, InHull.of_mem⟩

/-! ## Exact rational computation -/

section Map

variable {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
theorem gram_map (f : K →+* L) {k : ℕ} (w : Fin k → Fin n → K) :
    gram (fun i => f ∘ w i) = f.mapMatrix (gram w) := by
  ext i j; simp [gram, RingHom.map_dotProduct]

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
theorem coords_map (f : K →+* L) {k : ℕ} (w : Fin k → Fin n → K) (d : Fin n → K) :
    coords (fun i => f ∘ w i) (f ∘ d) = f ∘ coords w d := by
  ext i
  simp only [coords, gram_map, ← RingHom.map_det, ← RingHom.map_adjugate, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
  congr 1
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul]
  rfl

/-- **The certificate is invariant under an order embedding of fields.** -/
theorem inSimplex_map_iff (f : K →+* L) (hf : StrictMono f) {k : ℕ} (v₀ p : Fin n → K)
    (w : Fin k → Fin n → K) :
    InSimplex (f ∘ v₀) (f ∘ p) (fun i => f ∘ w i) ↔ InSimplex v₀ p w := by
  have hsub : f ∘ p - f ∘ v₀ = f ∘ (p - v₀) := by ext; simp
  have hc := coords_map f w (p - v₀)
  unfold InSimplex
  rw [hsub, hc, gram_map, ← RingHom.map_det]
  simp only [Function.comp_apply, map_ne_zero]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · intro h; ext l
      have := congrFun h l
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← map_mul,
        ← map_sum] at this
      simpa [Finset.sum_apply] using hf.injective this
    · intro h; ext l
      have hl := congrArg f (congrFun h l)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hl
      simpa [Finset.sum_apply] using hl
  · refine forall_congr' fun i => ?_
    rw [← map_zero f]; exact hf.le_iff_le
  · rw [← map_sum, ← map_one f]; exact hf.le_iff_le

/-- **`InHull` is invariant under an order embedding of fields.** -/
theorem inHull_map_iff (f : K →+* L) (hf : StrictMono f) {N : ℕ} (p : Fin n → K)
    (S : Fin N → Fin n → K) : InHull (f ∘ p) (fun a => f ∘ S a) ↔ InHull p S := by
  unfold InHull
  refine exists_congr fun m => exists_congr fun σ => ?_
  have : edges (fun a => f ∘ S a) σ = fun i => f ∘ edges S σ i := by
    funext i; ext; simp [edges]
  rw [this]
  exact and_congr Iff.rfl (inSimplex_map_iff f hf _ _ _)

/-- **Rational data: the computation over `ℚ` decides real convex-hull
membership.** -/
theorem inHull_rat_iff {N : ℕ} (p : Fin n → ℚ) (S : Fin N → Fin n → ℚ) :
    InHull p S ↔ (fun i => (p i : ℝ)) ∈ convexHull ℝ (range fun a i => (S a i : ℝ)) := by
  rw [← inHull_iff, ← inHull_map_iff (Rat.castHom ℝ) Rat.cast_strictMono]
  rfl

end Map

end ComputationalGeometry.Hull
