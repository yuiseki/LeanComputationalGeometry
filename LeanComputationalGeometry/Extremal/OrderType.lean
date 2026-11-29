import LeanComputationalGeometry.Triangle
import LeanComputationalGeometry.Segment

/-!
# Order types and the Grassmann–Plücker relations

The order type of a finite configuration `x : Fin n → Point2D` is the sign of
the orientation of each triple (`orderType`). It is the combinatorial shadow
of the configuration used to reduce continuous questions to finitely many
sign patterns.

- `orient_plucker` (three-term Grassmann–Plücker relation) and `orient_four`
  (the affine relation of four points) hold for all points. A real
  configuration's signs therefore satisfy `not_all_pos_of_sum_eq_zero`-type
  constraints; these are necessary conditions on a sign assignment, not
  sufficient for it to come from points (realizability is a different,
  harder question, and nothing here claims it).
- `orderType_comp`: restriction to a subconfiguration and relabelling act by
  reindexing. `orient_linear_map`: a linear map `M` multiplies every
  orientation by `det M`, so maps of positive determinant (rotations,
  positive scalings, shears) and translations keep the order type, and
  reflections (`det < 0`) reverse every sign (`orderType_map_pos`,
  `orderType_map_neg`, `orderType_translate`).
- The order type does not determine areas or distances
  (`orderType_scale`): scaling by 2 keeps it and multiplies areas by 4.
- `mem_toSet_iff_signs`: point-in-triangle is decided by four signs;
  `Segment.intersects_iff_crossTest_of_generalPosition` (in `Segment.lean`)
  already decides segment crossing by four signs.
-/

namespace ComputationalGeometry

open Point2D

/-- **Three-term Grassmann–Plücker relation.** For any five points, with `a`
as the common apex. -/
theorem orient_plucker (a b c d e : Point2D) :
    orient a b c * orient a d e - orient a b d * orient a c e + orient a b e * orient a c d = 0 := by
  simp only [orient_def]; ring

/-- The orientations of the four triples of four points are affinely related. -/
theorem orient_four (a b c d : Point2D) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  simp only [orient_def]; ring

/-- Three reals with sum zero are not all positive and not all negative. -/
theorem not_all_same_sign_of_sum_eq_zero {u v w : ℝ} (h : u + v + w = 0) :
    ¬ (0 < u ∧ 0 < v ∧ 0 < w) ∧ ¬ (u < 0 ∧ v < 0 ∧ w < 0) := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> linarith

/-- The sign condition the Grassmann–Plücker relation imposes on any five points. -/
theorem plucker_signs (a b c d e : Point2D) :
    ¬ (0 < orient a b c * orient a d e ∧ 0 < -(orient a b d * orient a c e) ∧
        0 < orient a b e * orient a c d) ∧
      ¬ (orient a b c * orient a d e < 0 ∧ -(orient a b d * orient a c e) < 0 ∧
        orient a b e * orient a c d < 0) :=
  not_all_same_sign_of_sum_eq_zero (by linear_combination orient_plucker a b c d e)

/-- The order type: the sign of the orientation of each triple. -/
noncomputable def orderType {n : ℕ} (x : Fin n → Point2D) (i j k : Fin n) : SignType :=
  SignType.sign (orient (x i) (x j) (x k))

/-- Restricting to a subconfiguration, or relabelling, reindexes the order type. -/
theorem orderType_comp {m n : ℕ} (x : Fin n → Point2D) (e : Fin m → Fin n) (i j k : Fin m) :
    orderType (x ∘ e) i j k = orderType x (e i) (e j) (e k) := rfl

/-- Swapping two arguments negates the order type. -/
theorem orderType_swap₁₂ {n : ℕ} (x : Fin n → Point2D) (i j k : Fin n) :
    orderType x j i k = -orderType x i j k := by
  unfold orderType; rw [orient_swap₁₂, Left.sign_neg]

theorem orderType_swap₂₃ {n : ℕ} (x : Fin n → Point2D) (i j k : Fin n) :
    orderType x i k j = -orderType x i j k := by
  unfold orderType; rw [orient_swap₂₃, Left.sign_neg]

/-- The linear map with matrix `[[m₀₀, m₀₁], [m₁₀, m₁₁]]`. -/
noncomputable def matMap (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (p : Point2D) : Point2D :=
  mk (m₀₀ * p.x + m₀₁ * p.y) (m₁₀ * p.x + m₁₁ * p.y)

/-- A linear map multiplies every orientation by its determinant. -/
theorem orient_linear_map (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (a b c : Point2D) :
    orient (matMap m₀₀ m₀₁ m₁₀ m₁₁ a) (matMap m₀₀ m₀₁ m₁₀ m₁₁ b) (matMap m₀₀ m₀₁ m₁₀ m₁₁ c) =
      (m₀₀ * m₁₁ - m₀₁ * m₁₀) * orient a b c := by
  simp only [orient_def, matMap, x_mk, y_mk]; ring

theorem orderType_map_pos {n : ℕ} (x : Fin n → Point2D) {m₀₀ m₀₁ m₁₀ m₁₁ : ℝ}
    (h : 0 < m₀₀ * m₁₁ - m₀₁ * m₁₀) :
    orderType (matMap m₀₀ m₀₁ m₁₀ m₁₁ ∘ x) = orderType x := by
  funext i j k
  simp [orderType, orient_linear_map, sign_mul, sign_pos h]

theorem orderType_map_neg {n : ℕ} (x : Fin n → Point2D) {m₀₀ m₀₁ m₁₀ m₁₁ : ℝ}
    (h : m₀₀ * m₁₁ - m₀₁ * m₁₀ < 0) (i j k : Fin n) :
    orderType (matMap m₀₀ m₀₁ m₁₀ m₁₁ ∘ x) i j k = -orderType x i j k := by
  simp [orderType, orient_linear_map, sign_mul, sign_neg h]

theorem orderType_translate {n : ℕ} (x : Fin n → Point2D) (v : Point2D) :
    orderType (fun i => x i + v) = orderType x := by
  funext i j k
  simp [orderType, orient_add_vec]

/-- The order type does not determine areas: scaling by 2 keeps the order
type and multiplies every orientation (twice the area) by 4. -/
theorem orderType_scale {n : ℕ} (x : Fin n → Point2D) :
    orderType (matMap 2 0 0 2 ∘ x) = orderType x ∧
      ∀ i j k, orient (matMap 2 0 0 2 (x i)) (matMap 2 0 0 2 (x j)) (matMap 2 0 0 2 (x k)) =
        4 * orient (x i) (x j) (x k) :=
  ⟨orderType_map_pos x (by norm_num), fun i j k => by rw [orient_linear_map]; ring⟩

/-- Point in a counterclockwise triangle, decided by signs only. -/
theorem mem_toSet_iff_signs (T : Triangle) (h : T.IsCCW) (p : Point2D) :
    p ∈ T.toSet ↔ 0 ≤ SignType.sign (orient T.a T.b p) ∧ 0 ≤ SignType.sign (orient T.b T.c p) ∧
      0 ≤ SignType.sign (orient T.c T.a p) := by
  rw [Triangle.mem_toSet_iff_containsTest h]
  simp [Triangle.ContainsTest, sign_nonneg_iff]

/-! ## Four points: convex position and crossings -/

/-- Membership in the closed triangle, by signs, for a point on none of its
edge lines. -/
theorem mem_convexHull_iff_signs {a b c p : Point2D} (h : orient a b c ≠ 0)
    (h₁ : orient a b p ≠ 0) (h₂ : orient b c p ≠ 0) (h₃ : orient c a p ≠ 0) :
    p ∈ convexHull ℝ {a, b, c} ↔
      (0 < orient a b c ∧ 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p) ∨
      (orient a b c < 0 ∧ orient a b p < 0 ∧ orient b c p < 0 ∧ orient c a p < 0) := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hT : (⟨a, c, b⟩ : Triangle).IsCCW := by
      show 0 < orient a c b; rw [orient_swap₂₃]; linarith
    have hset : convexHull ℝ {a, b, c} = (⟨a, c, b⟩ : Triangle).toSet := by
      simp only [Triangle.toSet]; rw [Set.pair_comm b c]
    rw [hset, Triangle.mem_toSet_iff_containsTest hT]
    simp only [Triangle.ContainsTest]
    have e1 : orient a c p = -orient c a p := by rw [orient_swap₁₂]
    have e2 : orient c b p = -orient b c p := by rw [orient_swap₁₂]
    have e3 : orient b a p = -orient a b p := by rw [orient_swap₁₂]
    rw [e1, e2, e3]
    constructor
    · rintro ⟨k1, k2, k3⟩
      exact Or.inr ⟨hneg, lt_of_le_of_ne (by linarith) h₁, lt_of_le_of_ne (by linarith) h₂,
        lt_of_le_of_ne (by linarith) h₃⟩
    · rintro (⟨k, -⟩ | ⟨-, k1, k2, k3⟩)
      · linarith
      · exact ⟨by linarith, by linarith, by linarith⟩
  · rw [show convexHull ℝ {a, b, c} = (⟨a, b, c⟩ : Triangle).toSet from rfl,
      Triangle.mem_toSet_iff_containsTest (T := ⟨a, b, c⟩) hpos]
    simp only [Triangle.ContainsTest]
    constructor
    · rintro ⟨k1, k2, k3⟩
      exact Or.inl ⟨hpos, lt_of_le_of_ne k1 (Ne.symm h₁), lt_of_le_of_ne k2 (Ne.symm h₂),
        lt_of_le_of_ne k3 (Ne.symm h₃)⟩
    · rintro (⟨-, k1, k2, k3⟩ | ⟨k, -⟩)
      · exact ⟨k1.le, k2.le, k3.le⟩
      · linarith

/-- Four points are in convex position: none is in the triangle of the others. -/
def ConvexPosition4 (a b c d : Point2D) : Prop :=
  d ∉ convexHull ℝ {a, b, c} ∧ c ∉ convexHull ℝ {a, b, d} ∧ b ∉ convexHull ℝ {a, c, d} ∧
    a ∉ convexHull ℝ {b, c, d}

/-- The segment between two points. -/
def seg (a b : Point2D) : Segment := ⟨a, b⟩

theorem intersects_seg_iff {a b c d : Point2D} (h₁ : orient a b c ≠ 0) (h₂ : orient a b d ≠ 0)
    (h₃ : orient c d a ≠ 0) (h₄ : orient c d b ≠ 0) :
    Intersects (seg a b) (seg c d) ↔ orient a b c * orient a b d < 0 ∧
      orient c d a * orient c d b < 0 :=
  intersects_iff_crossTest_of_generalPosition ⟨h₁, h₂, h₃, h₄⟩

/-- The sign core of `convexPosition4_iff`: for the four orientations `s₁ = abc`,
`s₂ = abd`, `s₃ = acd`, `s₄ = bcd`, which satisfy `s₄ - s₃ + s₂ - s₁ = 0`. -/
theorem four_sign_core {s₁ s₂ s₃ s₄ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (h₃ : s₃ ≠ 0) (h₄ : s₄ ≠ 0)
    (rel : s₄ - s₃ + s₂ - s₁ = 0) :
    ((¬ ((0 < s₁ ∧ 0 < s₂ ∧ 0 < s₄ ∧ 0 < -s₃) ∨ (s₁ < 0 ∧ s₂ < 0 ∧ s₄ < 0 ∧ -s₃ < 0)) ∧
      ¬ ((0 < s₂ ∧ 0 < s₁ ∧ 0 < -s₄ ∧ 0 < s₃) ∨ (s₂ < 0 ∧ s₁ < 0 ∧ -s₄ < 0 ∧ s₃ < 0)) ∧
      ¬ ((0 < s₃ ∧ 0 < -s₁ ∧ 0 < s₄ ∧ 0 < s₂) ∨ (s₃ < 0 ∧ -s₁ < 0 ∧ s₄ < 0 ∧ s₂ < 0)) ∧
      ¬ ((0 < s₄ ∧ 0 < s₁ ∧ 0 < s₃ ∧ 0 < -s₂) ∨ (s₄ < 0 ∧ s₁ < 0 ∧ s₃ < 0 ∧ -s₂ < 0))) ↔
      ((s₁ * s₂ < 0 ∧ s₃ * s₄ < 0) ∨ (-s₁ * s₃ < 0 ∧ s₂ * -s₄ < 0) ∨
        (-s₂ * -s₃ < 0 ∧ s₁ * s₄ < 0))) ∧
    ¬ ((s₁ * s₂ < 0 ∧ s₃ * s₄ < 0) ∧ (-s₁ * s₃ < 0 ∧ s₂ * -s₄ < 0)) ∧
    ¬ ((s₁ * s₂ < 0 ∧ s₃ * s₄ < 0) ∧ (-s₂ * -s₃ < 0 ∧ s₁ * s₄ < 0)) ∧
    ¬ ((-s₁ * s₃ < 0 ∧ s₂ * -s₄ < 0) ∧ (-s₂ * -s₃ < 0 ∧ s₁ * s₄ < 0)) := by
  rcases lt_or_gt_of_ne h₁ with k₁ | k₁ <;> rcases lt_or_gt_of_ne h₂ with k₂ | k₂ <;>
    rcases lt_or_gt_of_ne h₃ with k₃ | k₃ <;> rcases lt_or_gt_of_ne h₄ with k₄ | k₄ <;>
    simp [mul_neg_iff, mul_pos_iff, k₁, k₂, k₃, k₄, not_lt.mpr k₁.le, not_lt.mpr k₂.le, not_lt.mpr k₃.le,
      not_lt.mpr k₄.le] <;> linarith

/-- **Four points in general position.** They are in convex position exactly
when one of the three ways to pair them gives crossing segments; and at most
one pairing crosses. -/
theorem convexPosition4_iff {a b c d : Point2D} (h₁ : orient a b c ≠ 0) (h₂ : orient a b d ≠ 0)
    (h₃ : orient a c d ≠ 0) (h₄ : orient b c d ≠ 0) :
    (ConvexPosition4 a b c d ↔ Intersects (seg a b) (seg c d) ∨ Intersects (seg a c) (seg b d) ∨
        Intersects (seg a d) (seg b c)) ∧
      ¬ (Intersects (seg a b) (seg c d) ∧ Intersects (seg a c) (seg b d)) ∧
      ¬ (Intersects (seg a b) (seg c d) ∧ Intersects (seg a d) (seg b c)) ∧
      ¬ (Intersects (seg a c) (seg b d) ∧ Intersects (seg a d) (seg b c)) := by
  -- every orientation involved, as ± one of the four
  set s₁ := orient a b c; set s₂ := orient a b d; set s₃ := orient a c d; set s₄ := orient b c d
  have rel : s₄ - s₃ + s₂ - s₁ = 0 := orient_four a b c d
  have e_cad : orient c a d = -s₃ := by simp only [s₃, orient_def]; ring
  have e_bdc : orient b d c = -s₄ := by simp only [s₄, orient_def]; ring
  have e_dac : orient d a c = s₃ := by simp only [s₃, orient_def]; ring
  have e_acb : orient a c b = -s₁ := by simp only [s₁, orient_def]; ring
  have e_cdb : orient c d b = s₄ := by simp only [s₄, orient_def]; ring
  have e_dab : orient d a b = s₂ := by simp only [s₂, orient_def]; ring
  have e_bca : orient b c a = s₁ := by simp only [s₁, orient_def]; ring
  have e_cda : orient c d a = s₃ := by simp only [s₃, orient_def]; ring
  have e_dba : orient d b a = -s₂ := by simp only [s₂, orient_def]; ring
  have e_bda : orient b d a = s₂ := by simp only [s₂, orient_def]; ring
  have e_adb : orient a d b = -s₂ := by simp only [s₂, orient_def]; ring
  have e_adc : orient a d c = -s₃ := by simp only [s₃, orient_def]; ring
  have n : ∀ {t : ℝ}, t ≠ 0 → -t ≠ 0 := fun h => neg_ne_zero.mpr h
  rw [ConvexPosition4, mem_convexHull_iff_signs h₁ h₂ h₄ (by rw [e_cad]; exact n h₃),
    mem_convexHull_iff_signs h₂ h₁ (by rw [e_bdc]; exact n h₄) (by rw [e_dac]; exact h₃),
    mem_convexHull_iff_signs h₃ (by rw [e_acb]; exact n h₁) (by rw [e_cdb]; exact h₄)
      (by rw [e_dab]; exact h₂),
    mem_convexHull_iff_signs h₄ (by rw [e_bca]; exact h₁) (by rw [e_cda]; exact h₃)
      (by rw [e_dba]; exact n h₂),
    intersects_seg_iff h₁ h₂ (by rw [e_cda]; exact h₃) (by rw [e_cdb]; exact h₄),
    intersects_seg_iff (by rw [e_acb]; exact n h₁) h₃ (by rw [e_bda]; exact h₂)
      (by rw [e_bdc]; exact n h₄),
    intersects_seg_iff (by rw [e_adb]; exact n h₂) (by rw [e_adc]; exact n h₃)
      (by rw [e_bca]; exact h₁) h₄]
  rw [e_cad, e_bdc, e_dac, e_acb, e_cdb, e_dab, e_bca, e_cda, e_dba, e_bda, e_adb, e_adc]
  exact four_sign_core h₁ h₂ h₃ h₄ rel

end ComputationalGeometry
