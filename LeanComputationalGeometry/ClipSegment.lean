import LeanComputationalGeometry.Segment

/-!
# Cutting a segment to a rectangle (Liang–Barsky)

The point at the parameter `t` of a segment is in a rectangle when four conditions `p t ≤ q` hold.
Each of them moves one end of an interval of parameters, and what is left is the part of the
segment in the rectangle.

* `mem_narrow`: one condition; `mem_foldl_narrow`: any number of them.
* `lineMap_mem_rect_iff`: **the interval that is left is exactly the part in the rectangle.**
* `clip_eq_empty_iff`: nothing is left exactly when the segment misses the rectangle.
-/

namespace ComputationalGeometry

open Point2D Set

/-- Narrow the interval `I` by the condition `p t ≤ q`, given as the pair `(p, q)`.  A condition
that no parameter meets leaves an interval that ends before it begins. -/
noncomputable def narrow (I c : ℝ × ℝ) : ℝ × ℝ :=
  if c.1 = 0 then (if c.2 < 0 then (1, 0) else I)
  else if c.1 < 0 then (max I.1 (c.2 / c.1), I.2) else (I.1, min I.2 (c.2 / c.1))

theorem mem_narrow (I c : ℝ × ℝ) (t : ℝ) :
    t ∈ Icc (narrow I c).1 (narrow I c).2 ↔ t ∈ Icc I.1 I.2 ∧ c.1 * t ≤ c.2 := by
  unfold narrow
  split_ifs with h h2 h3
  · simp only [h, zero_mul, mem_Icc]
    constructor
    · rintro ⟨a, b⟩; linarith
    · rintro ⟨_, a⟩; linarith
  · simp only [h, zero_mul, not_lt.1 h2, and_true]
  · have : c.2 / c.1 ≤ t ↔ c.1 * t ≤ c.2 := by rw [div_le_iff_of_neg h3, mul_comm]
    simp only [mem_Icc, max_le_iff, this]
    tauto
  · have h4 : 0 < c.1 := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h)
    have : t ≤ c.2 / c.1 ↔ c.1 * t ≤ c.2 := by rw [le_div_iff₀ h4, mul_comm]
    simp only [mem_Icc, le_min_iff, this]
    tauto

theorem mem_foldl_narrow (cs : List (ℝ × ℝ)) (I : ℝ × ℝ) (t : ℝ) :
    t ∈ Icc (cs.foldl narrow I).1 (cs.foldl narrow I).2 ↔
      t ∈ Icc I.1 I.2 ∧ ∀ c ∈ cs, c.1 * t ≤ c.2 := by
  induction cs generalizing I with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, mem_narrow]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- The four conditions for a rectangle. -/
noncomputable def rectConditions (x₀ y₀ x₁ y₁ : ℝ) (a b : Point2D) : List (ℝ × ℝ) :=
  [(-(b.x - a.x), a.x - x₀), (b.x - a.x, x₁ - a.x), (-(b.y - a.y), a.y - y₀),
    (b.y - a.y, y₁ - a.y)]

/-- The parameters that are left. -/
noncomputable def clipParams (x₀ y₀ x₁ y₁ : ℝ) (a b : Point2D) : ℝ × ℝ :=
  (rectConditions x₀ y₀ x₁ y₁ a b).foldl narrow (0, 1)

/-- **Liang–Barsky**: the parameters that are left are those of the points in the rectangle. -/
theorem lineMap_mem_rect_iff (x₀ y₀ x₁ y₁ : ℝ) (a b : Point2D) (t : ℝ) :
    t ∈ Icc (clipParams x₀ y₀ x₁ y₁ a b).1 (clipParams x₀ y₀ x₁ y₁ a b).2 ↔
      t ∈ Icc (0 : ℝ) 1 ∧ (AffineMap.lineMap a b t : Point2D).x ∈ Icc x₀ x₁ ∧
        (AffineMap.lineMap a b t : Point2D).y ∈ Icc y₀ y₁ := by
  rw [clipParams, mem_foldl_narrow]
  simp only [rectConditions, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, x_add, y_add, x_smul, y_smul,
    x_sub, y_sub, mem_Icc]
  constructor
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨h, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨h, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩

/-- **Nothing is left exactly when the segment misses the rectangle.** -/
theorem clip_eq_empty_iff (x₀ y₀ x₁ y₁ : ℝ) (a b : Point2D) :
    (clipParams x₀ y₀ x₁ y₁ a b).2 < (clipParams x₀ y₀ x₁ y₁ a b).1 ↔
      ∀ p ∈ segment ℝ a b, ¬(p.x ∈ Icc x₀ x₁ ∧ p.y ∈ Icc y₀ y₁) := by
  rw [← not_le, ← nonempty_Icc, not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem,
    segment_eq_image_lineMap]
  simp only [lineMap_mem_rect_iff, forall_mem_image]
  exact ⟨fun h t ht h' => h t ⟨ht, h'⟩, fun h t ht => h ht.1 ht.2⟩

end ComputationalGeometry
