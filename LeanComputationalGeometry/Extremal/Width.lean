import LeanComputationalGeometry.Extremal.ConvexPolygon
import LeanComputationalGeometry.Extremal.OrderType

/-!
# Support function and width of a convex polygon

For vertices `V : Fin n → Point2D` and a direction `(α, β)`:

- `supportFn V α β = max_i (α x_i + β y_i)`, the support function of the
  vertex set (equal to that of its convex hull, since a linear functional is
  maximized at a vertex);
- `widthFn V α β = supportFn V α β + supportFn V (−α) (−β)`, the width of the
  polygon across the direction (`max − min` of the functional).

`sum_abs_lf_eq_two_width`: for a strictly convex polygon the total variation
of any linear functional around the boundary is twice the width
(`sum_abs_lf_eq`). With the direction and its normal this gives the
perimeter of the circumscribed rectangle in any orientation
(`rect_perimeter_eq`); `(1, 0)` and `(0, 1)` give `l1_perimeter_eq`.
The support function is additive under translation, positively homogeneous,
and covariant under linear maps (`supportFn_matMap`; rotations are the case
of an orthogonal matrix), so the width is invariant under translation and
rotation and scales with similarity.

Not done here: Cauchy's formula (perimeter as the integral of the width over
directions) and rotating calipers; both would build on `widthFn`.
-/

namespace ComputationalGeometry

open Point2D Finset

variable {n : ℕ} [NeZero n]

/-- The support function of the vertex set in the direction `(α, β)`. -/
noncomputable def supportFn (V : Fin n → Point2D) (α β : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => lf α β (V i)

/-- The width across the direction `(α, β)`. -/
noncomputable def widthFn (V : Fin n → Point2D) (α β : ℝ) : ℝ :=
  supportFn V α β + supportFn V (-α) (-β)

theorem lf_le_supportFn (V : Fin n → Point2D) (α β : ℝ) (i : Fin n) :
    lf α β (V i) ≤ supportFn V α β :=
  le_sup' (fun i => lf α β (V i)) (mem_univ i)

theorem supportFn_le_iff {V : Fin n → Point2D} {α β c : ℝ} :
    supportFn V α β ≤ c ↔ ∀ i, lf α β (V i) ≤ c := by
  simp [supportFn, sup'_le_iff]

theorem lf_neg (α β : ℝ) (p : Point2D) : lf (-α) (-β) p = -lf α β p := by
  simp only [lf]; ring

theorem supportFn_eq_of_max {V : Fin n → Point2D} {α β : ℝ} {M : Fin n}
    (hM : ∀ i, lf α β (V i) ≤ lf α β (V M)) : supportFn V α β = lf α β (V M) :=
  le_antisymm (supportFn_le_iff.mpr hM) (lf_le_supportFn V α β M)

theorem widthFn_eq {V : Fin n → Point2D} {α β : ℝ} {s M : Fin n}
    (h : ∀ i, lf α β (V s) ≤ lf α β (V i) ∧ lf α β (V i) ≤ lf α β (V M)) :
    widthFn V α β = lf α β (V M) - lf α β (V s) := by
  unfold widthFn
  rw [supportFn_eq_of_max fun i => (h i).2,
    supportFn_eq_of_max (M := s) fun i => by rw [lf_neg, lf_neg]; linarith [(h i).1], lf_neg]
  ring

theorem widthFn_nonneg (V : Fin n → Point2D) (α β : ℝ) : 0 ≤ widthFn V α β := by
  have h1 := lf_le_supportFn V α β 0
  have h2 := lf_le_supportFn V (-α) (-β) 0
  rw [lf_neg] at h2
  unfold widthFn; linarith

/-- **Total variation is twice the width.** -/
theorem sum_abs_lf_eq_two_width {V : Fin n → Point2D} (hn : 3 ≤ n) (hV : StrictlyConvexSeq V)
    (α β : ℝ) : ∑ i, |lf α β (V (i + 1)) - lf α β (V i)| = 2 * widthFn V α β := by
  obtain ⟨s, M, h, hsum⟩ := sum_abs_lf_eq hn hV α β
  rw [hsum, widthFn_eq h]

/-- **The circumscribed rectangle in any orientation.** For a direction
`(α, β)` and its normal `(−β, α)`, the sum of the two total variations around
a convex polygon is twice the rectangle's half-perimeter: the perimeter of
the bounding rectangle with sides along these directions (for a unit
direction). -/
theorem rect_perimeter_eq {V : Fin n → Point2D} (hn : 3 ≤ n) (hV : StrictlyConvexSeq V)
    (α β : ℝ) :
    ∑ i, (|lf α β (V (i + 1)) - lf α β (V i)| + |lf (-β) α (V (i + 1)) - lf (-β) α (V i)|) =
      2 * (widthFn V α β + widthFn V (-β) α) := by
  rw [sum_add_distrib, sum_abs_lf_eq_two_width hn hV, sum_abs_lf_eq_two_width hn hV]; ring

/-- The polygon lies in the strip of the width. -/
theorem mem_strip (V : Fin n → Point2D) (α β : ℝ) (i : Fin n) :
    -supportFn V (-α) (-β) ≤ lf α β (V i) ∧ lf α β (V i) ≤ supportFn V α β := by
  have := lf_le_supportFn V (-α) (-β) i
  rw [lf_neg] at this
  exact ⟨by linarith, lf_le_supportFn V α β i⟩

theorem lf_add (α β : ℝ) (p q : Point2D) : lf α β (p + q) = lf α β p + lf α β q := by
  simp only [lf, x_add, y_add]; ring

/-- Translation adds a constant to the support function. -/
theorem supportFn_translate (V : Fin n → Point2D) (t : Point2D) (α β : ℝ) :
    supportFn (fun i => V i + t) α β = supportFn V α β + lf α β t := by
  apply le_antisymm
  · rw [supportFn_le_iff]; intro i; rw [lf_add]; linarith [lf_le_supportFn V α β i]
  · obtain ⟨M, -, hM⟩ := exists_max_image univ (fun i => lf α β (V i)) univ_nonempty
    rw [supportFn_eq_of_max (fun i => hM i (mem_univ i))]
    have := lf_le_supportFn (fun i => V i + t) α β M
    simp only [lf_add] at this; linarith

theorem widthFn_translate (V : Fin n → Point2D) (t : Point2D) (α β : ℝ) :
    widthFn (fun i => V i + t) α β = widthFn V α β := by
  unfold widthFn
  rw [supportFn_translate, supportFn_translate, lf_neg]; ring

/-- Linear maps: `h_{M V}(d) = h_V(Mᵀ d)`. -/
theorem lf_matMap (m₀₀ m₀₁ m₁₀ m₁₁ α β : ℝ) (p : Point2D) :
    lf α β (matMap m₀₀ m₀₁ m₁₀ m₁₁ p) = lf (α * m₀₀ + β * m₁₀) (α * m₀₁ + β * m₁₁) p := by
  simp only [lf, matMap, x_mk, y_mk]; ring

theorem supportFn_matMap (V : Fin n → Point2D) (m₀₀ m₀₁ m₁₀ m₁₁ α β : ℝ) :
    supportFn (fun i => matMap m₀₀ m₀₁ m₁₀ m₁₁ (V i)) α β =
      supportFn V (α * m₀₀ + β * m₁₀) (α * m₀₁ + β * m₁₁) := by
  simp only [supportFn, lf_matMap]

/-- **Rotation.** The width of the rotated polygon across a direction is the
width of the polygon across the inversely rotated direction. -/
theorem widthFn_rotate (V : Fin n → Point2D) (c s α β : ℝ) :
    widthFn (fun i => matMap c (-s) s c (V i)) α β = widthFn V (α * c + β * s) (-(α * s) + β * c) := by
  unfold widthFn
  rw [supportFn_matMap, supportFn_matMap]
  congr 2 <;> ring

/-- **Similarity.** Scaling by `r ≥ 0` scales the width. -/
theorem widthFn_scale (V : Fin n → Point2D) {r : ℝ} (hr : 0 ≤ r) (α β : ℝ) :
    widthFn (fun i => matMap r 0 0 r (V i)) α β = r * widthFn V α β := by
  have key : ∀ a b, supportFn (fun i => matMap r 0 0 r (V i)) a b = r * supportFn V a b := by
    intro a b
    rw [supportFn_matMap]
    apply le_antisymm
    · rw [supportFn_le_iff]; intro i
      have := mul_le_mul_of_nonneg_left (lf_le_supportFn V a b i) hr
      calc lf (a * r + b * 0) (a * 0 + b * r) (V i) = r * lf a b (V i) := by simp only [lf]; ring
        _ ≤ _ := this
    · obtain ⟨M, -, hM⟩ := exists_max_image univ (fun i => lf a b (V i)) univ_nonempty
      rw [supportFn_eq_of_max (fun i => hM i (mem_univ i))]
      have := lf_le_supportFn V (a * r + b * 0) (a * 0 + b * r) M
      calc r * lf a b (V M) = lf (a * r + b * 0) (a * 0 + b * r) (V M) := by simp only [lf]; ring
        _ ≤ _ := this
  unfold widthFn; rw [key, key]; ring

end ComputationalGeometry
