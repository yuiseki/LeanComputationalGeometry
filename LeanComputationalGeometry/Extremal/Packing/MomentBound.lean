import LeanComputationalGeometry.Point
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Second moments of finite point configurations -/

namespace ComputationalGeometry

/-- The ordered-pair second moment identity in a real inner product space. -/
theorem sum_ordered_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) :
    (∑ i, ∑ j, ‖x i - x j‖ ^ 2) =
      2 * ((n : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖∑ i, x i‖ ^ 2) := by
  classical
  simp_rw [norm_sub_sq_real]
  have hinner : (∑ i, ∑ j, inner ℝ (x i) (x j)) = ‖∑ i, x i‖ ^ 2 := by
    calc
      (∑ i, ∑ j, inner ℝ (x i) (x j)) =
          ∑ i, inner ℝ (x i) (∑ j, x j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (inner_sum Finset.univ x (x i)).symm
      _ = inner ℝ (∑ i, x i) (∑ i, x i) := (sum_inner Finset.univ x _).symm
      _ = ‖∑ i, x i‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfirst : (∑ i : Fin n, ∑ j : Fin n, ‖x i‖ ^ 2) =
      (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ‖x i‖ ^ 2) =
          ∑ i : Fin n, (n : ℝ) * ‖x i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) := by rw [Finset.mul_sum]
  have hthird : (∑ i : Fin n, ∑ j : Fin n, ‖x j‖ ^ 2) =
      (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) := by
    rw [Finset.sum_comm, hfirst]
  have hmiddle : (∑ i : Fin n, ∑ j : Fin n, 2 * inner ℝ (x i) (x j)) =
      2 * ‖∑ i, x i‖ ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, 2 * inner ℝ (x i) (x j)) =
          ∑ i, 2 * (∑ j, inner ℝ (x i) (x j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum]
      _ = 2 * (∑ i : Fin n, ∑ j : Fin n, inner ℝ (x i) (x j)) := by
        rw [← Finset.mul_sum]
      _ = 2 * ‖∑ i, x i‖ ^ 2 := by rw [hinner]
  rw [hfirst, hthird, hmiddle]
  ring

/-- The ordered-pair second moment is twice the sum over index pairs `i < j`,
so each unordered pair contributes exactly once. -/
theorem sum_unordered_dist_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) :
    (∑ i, ∑ j, ‖x i - x j‖ ^ 2) =
      2 * (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) := by
  classical
  have hsplit (i j : Fin n) :
      ‖x i - x j‖ ^ 2 =
        (if i < j then ‖x i - x j‖ ^ 2 else 0) +
          (if j < i then ‖x i - x j‖ ^ 2 else 0) := by
    by_cases hij : i < j
    · simp [hij, not_lt.mpr (le_of_lt hij)]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst j
        simp
  have hlower :
      (∑ i : Fin n, ∑ j : Fin n,
        if j < i then ‖x i - x j‖ ^ 2 else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then ‖x i - x j‖ ^ 2 else 0) := by
    calc
      _ = ∑ j : Fin n, ∑ i : Fin n,
          if j < i then ‖x i - x j‖ ^ 2 else 0 := by
            exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun i j : Fin n => if j < i then ‖x i - x j‖ ^ 2 else 0)
      _ = ∑ j : Fin n, ∑ i : Fin n,
          if j < i then ‖x j - x i‖ ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hji : j < i
            · simp [hji, norm_sub_rev]
            · simp [hji]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          if i < j then ‖x i - x j‖ ^ 2 else 0 := rfl
  calc
    (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then ‖x i - x j‖ ^ 2 else 0) +
            (if j < i then ‖x i - x j‖ ^ 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n,
          if i < j then ‖x i - x j‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if j < i then ‖x i - x j‖ ^ 2 else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin n, ∑ j : Fin n,
          if i < j then ‖x i - x j‖ ^ 2 else 0) := by
      rw [hlower]
      ring

/-- The sum of squared distances over unordered pairs is the centered second
moment identity. -/
theorem sum_pairwise_dist_sq_eq_second_moment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) :
    (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) =
      (n : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖∑ i, x i‖ ^ 2 := by
  have hordered := sum_ordered_dist_sq x
  rw [sum_unordered_dist_sq] at hordered
  linarith

/-- A pairwise separation bound gives a lower bound on the ordered-pair
second-moment sum. -/
theorem card_mul_card_sub_one_mul_sq_le_sum_ordered_dist_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) :
    (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 ≤ ∑ i, ∑ j, ‖x i - x j‖ ^ 2 := by
  classical
  have hcount (i : Fin n) :
      (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
        ((n : ℝ) - 1) * δ ^ 2 := by
    calc
      (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
          ∑ j : Fin n, (δ ^ 2 - if j = i then δ ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hji : j = i <;> simp [hji]
      _ = (∑ j : Fin n, δ ^ 2) - (∑ j : Fin n, if j = i then δ ^ 2 else 0) := by
        rw [Finset.sum_sub_distrib]
      _ = ((n : ℝ) - 1) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hrow (i : Fin n) :
      ((n : ℝ) - 1) * δ ^ 2 ≤ ∑ j : Fin n, ‖x i - x j‖ ^ 2 := by
    rw [← hcount i]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · have hij : i ≠ j := fun h => hji h.symm
      simpa [hji] using (sq_le_sq₀ hδ (norm_nonneg _)).2 (hsep i j hij)
  calc
    (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 =
        ∑ i : Fin n, (((n : ℝ) - 1) * δ ^ 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hrow i

/-- If the ordered-pair second moment reaches its separation lower bound, then each
distinct pair reaches the prescribed distance. This extracts pointwise equality from
the finite sum of nonnegative squared-distance gaps. -/
theorem dist_eq_of_sum_ordered_dist_sq_eq_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖)
    (hsum : (∑ i, ∑ j, ‖x i - x j‖ ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2) :
    ∀ i j, i ≠ j → dist (x i) (x j) = δ := by
  classical
  have hrowCount (i : Fin n) :
      (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
        ((n : ℝ) - 1) * δ ^ 2 := by
    calc
      (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
          ∑ j : Fin n, (δ ^ 2 - if j = i then δ ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hji : j = i <;> simp [hji]
      _ = (∑ j : Fin n, δ ^ 2) - (∑ j : Fin n, if j = i then δ ^ 2 else 0) := by
        rw [Finset.sum_sub_distrib]
      _ = ((n : ℝ) - 1) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hlower :
      (∑ i : Fin n, ∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
        (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
    calc
      _ = ∑ i : Fin n, ((n : ℝ) - 1) * δ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hrowCount i
      _ = (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hrowLe (i : Fin n) :
      (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) ≤
        ∑ j : Fin n, ‖x i - x j‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · have hij : i ≠ j := fun h => hji h.symm
      simpa [hji] using (sq_le_sq₀ hδ (norm_nonneg _)).2 (hsep i j hij)
  have hrows :
      (∑ i : Fin n, (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2)) =
        ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 := by
    rw [hlower]
    exact hsum.symm
  have hrowEq (i : Fin n) :
      (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
        ∑ j : Fin n, ‖x i - x j‖ ^ 2 := by
    exact (Finset.sum_eq_sum_iff_of_le (fun i hi => hrowLe i)).mp hrows i
      (Finset.mem_univ i)
  intro i j hij
  have htermLe (k : Fin n) :
      (if k = i then (0 : ℝ) else δ ^ 2) ≤ ‖x i - x k‖ ^ 2 := by
    by_cases hki : k = i
    · simp [hki]
    · have hik : i ≠ k := fun h => hki h.symm
      simpa [hki] using (sq_le_sq₀ hδ (norm_nonneg _)).2 (hsep i k hik)
  have htermEq :=
    (Finset.sum_eq_sum_iff_of_le (fun k hk => htermLe k)).mp (hrowEq i) j
      (Finset.mem_univ j)
  have hji : j ≠ i := fun h => hij h.symm
  have hsq : ‖x i - x j‖ ^ 2 = δ ^ 2 := by
    simpa [hji] using htermEq.symm
  have hnorm : ‖x i - x j‖ = δ :=
    (sq_eq_sq₀ (norm_nonneg _) hδ).mp hsq
  simpa [dist_eq_norm] using hnorm

/-- The ordered-pair second moment is bounded above when all points lie in a
ball centered at the origin. -/
theorem sum_ordered_dist_sq_le_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    (∑ i, ∑ j, ‖x i - x j‖ ^ 2) ≤ 2 * (n : ℝ) ^ 2 * ρ ^ 2 := by
  have hnorms : (∑ i : Fin n, ‖x i‖ ^ 2) ≤ (n : ℝ) * ρ ^ 2 := by
    calc
      (∑ i : Fin n, ‖x i‖ ^ 2) ≤ ∑ i : Fin n, ρ ^ 2 :=
        Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hρ).2 (hbound i)
      _ = (n : ℝ) * ρ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [sum_ordered_dist_sq]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : 0 ≤ ‖∑ i : Fin n, x i‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnorms hn]

/-- Moment bound for a separated finite configuration inside a centered ball. -/
theorem moment_separation_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖)
    (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (n : ℝ) ^ 2 * ρ ^ 2 := by
  have hlower := card_mul_card_sub_one_mul_sq_le_sum_ordered_dist_sq x hδ hsep
  have hupper := sum_ordered_dist_sq_le_of_norm_le x hρ hbound
  nlinarith [hlower, hupper]

/-- Boundary points with zero centroid and a common pairwise distance make the
second-moment separation bound an equality. These are the geometric equality
conditions used in the circle-packing specialization. -/
theorem moment_separation_bound_eq_of_boundary_centroid_equidistant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {δ ρ : ℝ}
    (hnorm : ∀ i, ‖x i‖ = ρ)
    (hcentroid : ∑ i, x i = 0)
    (hequidistant : ∀ i j, i ≠ j → dist (x i) (x j) = δ) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 = (n : ℝ) ^ 2 * ρ ^ 2 := by
  classical
  have hpair : (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
    have hrow (i : Fin n) :
        (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
          ((n : ℝ) - 1) * δ ^ 2 := by
      calc
        (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
            ∑ j : Fin n, (δ ^ 2 - if j = i then δ ^ 2 else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hji : j = i <;> simp [hji]
        _ = (∑ j : Fin n, δ ^ 2) - (∑ j : Fin n, if j = i then δ ^ 2 else 0) := by
          rw [Finset.sum_sub_distrib]
        _ = ((n : ℝ) - 1) * δ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    calc
      (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · have hd := hequidistant i j (fun h => hji h.symm)
          have hnormdist : ‖x i - x j‖ = δ := by
            simpa [dist_eq_norm] using hd
          simp [hji, hnormdist]
      _ = ∑ i : Fin n, ((n : ℝ) - 1) * δ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hrow i
      _ = (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hnormsum : (∑ i : Fin n, ‖x i‖ ^ 2) = (n : ℝ) * ρ ^ 2 := by
    calc
      (∑ i : Fin n, ‖x i‖ ^ 2) = ∑ i : Fin n, ρ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hnorm i]
      _ = (n : ℝ) * ρ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have htotal := sum_ordered_dist_sq x
  rw [hnormsum, hcentroid] at htotal
  simp at htotal
  rw [hpair] at htotal
  nlinarith [htotal]

/-- Under a common pairwise-distance hypothesis, equality in the moment bound is equivalent
to every point lying on the bounding sphere and the centroid being zero. The equidistance
hypothesis is kept explicit: this characterizes the remaining equality conditions without
assuming that a general equality case is automatically equidistant. -/
theorem moment_separation_bound_eq_iff_boundary_centroid_of_equidistant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {δ ρ : ℝ}
    (hn : 2 ≤ n) (hρ : 0 ≤ ρ)
    (hbound : ∀ i, ‖x i‖ ≤ ρ)
    (hequidistant : ∀ i j, i ≠ j → dist (x i) (x j) = δ) :
    (((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 = (n : ℝ) ^ 2 * ρ ^ 2) ↔
      (∀ i, ‖x i‖ = ρ) ∧ ∑ i, x i = 0 := by
  constructor
  · intro heq
    classical
    have hpair : (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) =
        (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
      have hrow (i : Fin n) :
          (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
            ((n : ℝ) - 1) * δ ^ 2 := by
        calc
          (∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2) =
              ∑ j : Fin n, (δ ^ 2 - if j = i then δ ^ 2 else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hji : j = i <;> simp [hji]
          _ = (∑ j : Fin n, δ ^ 2) - (∑ j : Fin n, if j = i then δ ^ 2 else 0) := by
            rw [Finset.sum_sub_distrib]
          _ = ((n : ℝ) - 1) * δ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
      calc
        (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) =
            ∑ i : Fin n, ∑ j : Fin n, if j = i then (0 : ℝ) else δ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hji : j = i
          · simp [hji]
          · have hd := hequidistant i j (fun h => hji h.symm)
            have hnormdist : ‖x i - x j‖ = δ := by
              simpa [dist_eq_norm] using hd
            simp [hji, hnormdist]
        _ = ∑ i : Fin n, ((n : ℝ) - 1) * δ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrow i
        _ = (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    have hsumNormBound : (∑ i : Fin n, ‖x i‖ ^ 2) ≤ (n : ℝ) * ρ ^ 2 := by
      calc
        (∑ i : Fin n, ‖x i‖ ^ 2) ≤ ∑ i : Fin n, ρ ^ 2 :=
          Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hρ).2 (hbound i)
        _ = (n : ℝ) * ρ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have htotal := sum_ordered_dist_sq x
    rw [hpair] at htotal
    have hcentroid_nonneg : 0 ≤ ‖∑ i : Fin n, x i‖ ^ 2 := sq_nonneg _
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hscaled :
        (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 = 2 * (n : ℝ) ^ 2 * ρ ^ 2 := by
      nlinarith [heq]
    have hnormsum : (∑ i : Fin n, ‖x i‖ ^ 2) = (n : ℝ) * ρ ^ 2 := by
      nlinarith [htotal, hsumNormBound, hcentroid_nonneg, hscaled]
    have hcentroid_sq : ‖∑ i : Fin n, x i‖ ^ 2 = 0 := by
      nlinarith [htotal, hsumNormBound, hcentroid_nonneg, hscaled]
    have hcentroid_norm : ‖∑ i : Fin n, x i‖ = 0 := by nlinarith [hcentroid_sq]
    have hcentroid : ∑ i : Fin n, x i = 0 := norm_eq_zero.mp hcentroid_norm
    have hterm_le (i : Fin n) : ‖x i‖ ^ 2 ≤ ρ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hρ).2 (hbound i)
    have hconst : (∑ i : Fin n, ρ ^ 2) = (n : ℝ) * ρ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hterms : ∀ i : Fin n, ‖x i‖ ^ 2 = ρ ^ 2 := by
      have hsums : (∑ i : Fin n, ‖x i‖ ^ 2) = ∑ i : Fin n, ρ ^ 2 :=
        hnormsum.trans hconst.symm
      have heqTerms :=
        (Finset.sum_eq_sum_iff_of_le fun i hi => hterm_le i).mp hsums
      intro i
      exact heqTerms i (Finset.mem_univ i)
    have hboundary : ∀ i : Fin n, ‖x i‖ = ρ := by
      intro i
      exact (sq_eq_sq₀ (norm_nonneg _) hρ).mp (hterms i)
    exact ⟨hboundary, hcentroid⟩
  · rintro ⟨hnorm, hcentroid⟩
    exact moment_separation_bound_eq_of_boundary_centroid_equidistant x hnorm hcentroid
      hequidistant

/-- Full equality characterization for the second-moment separation bound. Unlike the
conditional equidistant version, this theorem derives the common pairwise distance from
equality in the bound, using equality in the finite sum of squared-distance inequalities. -/
theorem moment_separation_bound_eq_iff_boundary_centroid_equidistant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) {δ ρ : ℝ}
    (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖)
    (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    (((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 = (n : ℝ) ^ 2 * ρ ^ 2) ↔
      (∀ i, ‖x i‖ = ρ) ∧ (∑ i, x i = 0) ∧
        ∀ i j, i ≠ j → dist (x i) (x j) = δ := by
  constructor
  · intro heq
    have hlower :=
      card_mul_card_sub_one_mul_sq_le_sum_ordered_dist_sq x hδ hsep
    have hupper := sum_ordered_dist_sq_le_of_norm_le x hρ hbound
    have hscaled :
        (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 = 2 * (n : ℝ) ^ 2 * ρ ^ 2 := by
      nlinarith [heq]
    have htotal :
        (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) =
          (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
      nlinarith [hlower, hupper, hscaled]
    have hequidistant :=
      dist_eq_of_sum_ordered_dist_sq_eq_lower_bound x hδ hsep htotal
    have hbc :=
      (moment_separation_bound_eq_iff_boundary_centroid_of_equidistant x hn hρ hbound
        hequidistant).mp heq
    exact ⟨hbc.1, hbc.2, hequidistant⟩
  · rintro ⟨hnorm, hcentroid, hequidistant⟩
    exact moment_separation_bound_eq_of_boundary_centroid_equidistant x hnorm hcentroid
      hequidistant

/-- Four distinct points in the Euclidean plane cannot all have the same positive
pairwise distance. The proof translates one point to the origin; the three remaining
vectors would be linearly independent, contradicting the plane's dimension. -/
theorem no_four_equidistant_points_in_plane {δ : ℝ} (hδ : 0 < δ)
    (x : Fin 4 → Point2D)
    (hequidistant : ∀ i j, i ≠ j → dist (x i) (x j) = δ) : False := by
  classical
  let v : Fin 3 → Point2D := fun i => x i.succ - x 0
  have hnorm (i : Fin 3) : ‖v i‖ = δ := by
    have h := hequidistant i.succ 0 (Fin.succ_ne_zero _)
    simpa [v, dist_eq_norm] using h
  have hdist (i j : Fin 3) (hij : i ≠ j) : ‖v i - v j‖ = δ := by
    have h := hequidistant i.succ j.succ (by intro h; exact hij (Fin.succ_inj.mp h))
    simpa [v, dist_eq_norm, sub_sub_sub_cancel_right] using h
  have hinner (i j : Fin 3) (hij : i ≠ j) : inner ℝ (v i) (v j) = δ ^ 2 / 2 := by
    have hs := norm_sub_sq_real (v i) (v j)
    rw [hdist i j hij, hnorm i, hnorm j] at hs
    nlinarith [hs]
  have hdiag (i : Fin 3) : inner ℝ (v i) (v i) = δ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hnorm]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff (k : Fin 3) :
        (∑ j : Fin 3, c j * inner ℝ (v j) (v k)) = 0 := by
      have hi := congrArg (fun z : Point2D => inner ℝ z (v k)) hc
      simpa [sum_inner, inner_smul_left, smul_eq_mul] using hi
    have h0 : c 0 * δ ^ 2 + c 1 * (δ ^ 2 / 2) + c 2 * (δ ^ 2 / 2) = 0 := by
      simpa only [Fin.sum_univ_three, hdiag 0, hinner 1 0 (by decide),
        hinner 2 0 (by decide)] using hcoeff 0
    have h1 : c 0 * (δ ^ 2 / 2) + c 1 * δ ^ 2 + c 2 * (δ ^ 2 / 2) = 0 := by
      simpa only [Fin.sum_univ_three, hdiag 1, hinner 0 1 (by decide),
        hinner 2 1 (by decide)] using hcoeff 1
    have h2 : c 0 * (δ ^ 2 / 2) + c 1 * (δ ^ 2 / 2) + c 2 * δ ^ 2 = 0 := by
      simpa only [Fin.sum_univ_three, hdiag 2, hinner 0 2 (by decide),
        hinner 1 2 (by decide)] using hcoeff 2
    have hd : δ ^ 2 / 2 ≠ 0 := by positivity
    have he0 : 2 * c 0 + c 1 + c 2 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hd
      nlinarith [h0]
    have he1 : c 0 + 2 * c 1 + c 2 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hd
      nlinarith [h1]
    have he2 : c 0 + c 1 + 2 * c 2 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hd
      nlinarith [h2]
    have hc0 : c 0 = 0 := by nlinarith [he0, he1, he2]
    have hc1 : c 1 = 0 := by nlinarith [he0, he1, he2]
    have hc2 : c 2 = 0 := by nlinarith [he0, he1, he2]
    intro i
    fin_cases i <;> assumption
  have hcard := hli.fintype_card_le_finrank
  have hdim : Module.finrank ℝ Point2D = 2 := by simp [Point2D]
  have hcard' : 3 ≤ Module.finrank ℝ Point2D := hcard
  have : 3 ≤ 2 := by omega
  omega

/-- A planar configuration with one common positive distance has at most three points. -/
theorem no_large_equidistant_configuration_in_plane {n : ℕ} (hn : 4 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (x : Fin n → Point2D)
    (hequidistant : ∀ i j, i ≠ j → dist (x i) (x j) = δ) : False := by
  exact no_four_equidistant_points_in_plane hδ
    (fun i => x (Fin.castLEEmb hn i))
    (fun i j hij => hequidistant _ _ (fun h => hij ((Fin.castLEEmb hn).injective h)))

end ComputationalGeometry
