import LeanComputationalGeometry.Extremal
import LeanComputationalGeometry.Extremal.Fan
import LeanComputationalGeometry.Extremal.Maximin
import LeanComputationalGeometry.Extremal.ConvexPolygon
import LeanComputationalGeometry.Extremal.Triangulation

/-!
# The Heilbronn triangle problem

The definitions restate, symbol for symbol, those of Leaps in Bounds'
`LeapsInBounds/Statements/Heilbronn.lean` (which this library does not
import): points of the plane, the area `heilbronnArea` (`Extremal.lean`,
equal to `|orient| / 2`), the unit square `[0, 1]²` and the triangle
`(0,0), (1,0), (0,1)`, and bounds on the largest least area. Points may
coincide. In the triangle, Leaps in Bounds normalises areas by the area
`1/2` of the region: `Δ(n) ≥ a` is `LowerBound unitTriangle n (a / 2)`.

From the general theorems:

- `upperBound_of_convex`: on any convex region `K` of finite measure, the
  largest least area of `n ≥ 3` points is at most `volume K / (n - 2)`
  (the fan of `Extremal.Fan` and area additivity).
- `square_upperBound`: `H(n) ≤ 1/(n - 2)`; `triangle_upperBound`:
  `Δ(n) ≤ 1/(n - 2)`, both for every `n ≥ 3`.
- The problem is the maximin problem of `Extremal.Maximin` with the area as
  score (`isSpread_iff`), so its general facts apply without new proofs:
  the optimum is attained (`exists_optimal_square`, `exists_optimal_triangle`),
  relabelling and the symmetries of the square keep bounds
  (`isSpread_comp_perm`, `isSpread_reflect`, `isSpread_swap`), and the optimum
  does not increase with `n` (`LowerBound.of_succ`, `UpperBound.succ`).
-/

namespace ComputationalGeometry.Heilbronn

open MeasureTheory Set

/-- The unit square `[0, 1]²`. -/
def unitSquare : Set Point2D := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- The triangle with vertices `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
def unitTriangle : Set Point2D := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

/-- `x` places `n` points in `K`, each three forming a triangle of area at least `a`. -/
def IsSpread {n : ℕ} (K : Set Point2D) (a : ℝ) (x : Fin n → Point2D) : Prop :=
  (∀ i, x i ∈ K) ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a ≤ heilbronnArea (x i) (x j) (x k)

/-- Some `n` points in `K` have each three forming a triangle of area at least `a`. -/
def LowerBound (K : Set Point2D) (n : ℕ) (a : ℝ) : Prop :=
  ∃ x : Fin n → Point2D, IsSpread K a x

/-- Whenever `n` points in `K` have each three forming a triangle of area at
least `b`, `b ≤ a`. -/
def UpperBound (K : Set Point2D) (n : ℕ) (a : ℝ) : Prop :=
  ∀ b, ∀ x : Fin n → Point2D, IsSpread K b x → b ≤ a

theorem unitSquare_eq : unitSquare = unitSquareSet := rfl

theorem unitTriangle_eq : unitTriangle = stdTriangle.toSet := by
  rw [stdTriangle_toSet]; rfl

theorem volume_unitSquare : volume unitSquare = 1 := volume_unitSquareSet

theorem volume_unitTriangle : volume unitTriangle = 1 / 2 := by
  rw [unitTriangle_eq, volume_stdTriangle]

theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  simp only [unitSquare, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

theorem convex_unitTriangle : Convex ℝ unitTriangle := by
  rw [unitTriangle_eq]; exact convex_convexHull ℝ _

/-- **Upper bound from the fan.** On a convex region of finite measure, the
largest least area of `n ≥ 3` points is at most `volume K / (n - 2)`. -/
theorem upperBound_of_convex {K : Set Point2D} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤)
    {n : ℕ} (hn : 3 ≤ n) : UpperBound K n ((volume K).toReal / (n - 2 : ℕ)) := by
  intro b x ⟨hxK, hb⟩
  obtain ⟨i, j, k, hij, hik, hjk, h⟩ := exists_small_triangle hK hfin hn x hxK
  calc b ≤ heilbronnArea (x i) (x j) (x k) := hb i j k hij hjk hik
    _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
    _ ≤ _ := h

/-- `H(n) ≤ 1/(n - 2)` for `n ≥ 3`. -/
theorem square_upperBound {n : ℕ} (hn : 3 ≤ n) : UpperBound unitSquare n (1 / (n - 2 : ℕ)) := by
  have := upperBound_of_convex convex_unitSquare (by rw [volume_unitSquare]; simp) hn
  rwa [volume_unitSquare, ENNReal.toReal_one] at this

/-- `Δ(n) ≤ 1/(n - 2)` for `n ≥ 3`, with areas as fractions of the triangle's
area `1/2`, as in Leaps in Bounds. -/
theorem triangle_upperBound {n : ℕ} (hn : 3 ≤ n) :
    UpperBound unitTriangle n ((1 / (n - 2 : ℕ)) / 2) := by
  have := upperBound_of_convex convex_unitTriangle (by rw [volume_unitTriangle]; simp) hn
  rw [volume_unitTriangle] at this
  convert this using 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

theorem isSpread_iff {n : ℕ} {K : Set Point2D} {a : ℝ} {x : Fin n → Point2D} :
    IsSpread K a x ↔ IsSpread3 heilbronnArea K a x := Iff.rfl

theorem continuous_heilbronnArea :
    Continuous fun p : Point2D × Point2D × Point2D => heilbronnArea p.1 p.2.1 p.2.2 := by
  simp_rw [heilbronnArea_eq_orient]
  have h : Continuous fun p : Point2D × Point2D × Point2D => orient p.1 p.2.1 p.2.2 := by
    simp only [orient_def]; fun_prop
  exact (continuous_abs.comp h).div_const (2 : ℝ)

theorem isCompact_unitTriangle : IsCompact unitTriangle := by
  rw [unitTriangle_eq]
  exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

theorem isCompact_unitSquare : IsCompact unitSquare := by
  have hb : unitSquare ⊆ Metric.closedBall 0 2 := by
    intro p ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have h0 : Continuous fun p : Point2D => p 0 := Point2D.continuous_x
  have h1 : Continuous fun p : Point2D => p 1 := Point2D.continuous_y
  have c0 : Continuous fun _ : Point2D => (0 : ℝ) := continuous_const
  have c1 : Continuous fun _ : Point2D => (1 : ℝ) := continuous_const
  refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset hb)
  convert ((isClosed_le c0 h0).inter (isClosed_le h0 c1)).inter
    ((isClosed_le c0 h1).inter (isClosed_le h1 c1)) using 1
  ext; simp [unitSquare, and_assoc]

/-- `H(n)` is attained for `n ≥ 3`. -/
theorem exists_optimal_square {n : ℕ} (hn : 3 ≤ n) :
    ∃ a, LowerBound unitSquare n a ∧ UpperBound unitSquare n a := by
  obtain ⟨a, ⟨x, hx⟩, h⟩ := exists_optimal3 hn continuous_heilbronnArea isCompact_unitSquare
    ⟨0, by simp [unitSquare]⟩
  exact ⟨a, ⟨x, hx⟩, fun b y hy => h b y hy⟩

/-- `Δ(n)` is attained for `n ≥ 3`. -/
theorem exists_optimal_triangle {n : ℕ} (hn : 3 ≤ n) :
    ∃ a, LowerBound unitTriangle n a ∧ UpperBound unitTriangle n a := by
  obtain ⟨a, ⟨x, hx⟩, h⟩ := exists_optimal3 hn continuous_heilbronnArea isCompact_unitTriangle
    ⟨0, by simp [unitTriangle]⟩
  exact ⟨a, ⟨x, hx⟩, fun b y hy => h b y hy⟩

theorem isSpread_comp_perm {n : ℕ} {K : Set Point2D} {a : ℝ} (x : Fin n → Point2D)
    (σ : Equiv.Perm (Fin n)) : IsSpread K a (x ∘ σ) ↔ IsSpread K a x :=
  isSpread3_comp_perm x σ

theorem LowerBound.of_succ {K : Set Point2D} {n : ℕ} {a : ℝ} (h : LowerBound K (n + 1) a) :
    LowerBound K n a := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, IsSpread3.of_succ hx⟩

theorem UpperBound.succ {K : Set Point2D} {n : ℕ} {a : ℝ} (h : UpperBound K n a) :
    UpperBound K (n + 1) a := fun b _ hx => h b _ (IsSpread3.of_succ hx)

/-- The reflection `(x, y) ↦ (1 - x, y)` keeps the square and all areas. -/
theorem isSpread_reflect {n : ℕ} {a : ℝ} {x : Fin n → Point2D} (h : IsSpread unitSquare a x) :
    IsSpread unitSquare a ((fun p => Point2D.mk (1 - p 0) (p 1)) ∘ x) := by
  refine IsSpread3.map _ (fun p ⟨h1, h2, h3, h4⟩ => ?_) (fun p q r => ?_) h
  · simp only [unitSquare, mem_ofPred_eq]
    simp [Point2D.mk]; refine ⟨by linarith, by linarith, h3, h4⟩
  · simp only [heilbronnArea]
    simp [Point2D.mk]
    rw [← abs_neg]; congr 2; ring

/-- The swap `(x, y) ↦ (y, x)` keeps the square and all areas. -/
theorem isSpread_swap {n : ℕ} {a : ℝ} {x : Fin n → Point2D} (h : IsSpread unitSquare a x) :
    IsSpread unitSquare a ((fun p => Point2D.mk (p 1) (p 0)) ∘ x) := by
  refine IsSpread3.map _ (fun p ⟨h1, h2, h3, h4⟩ => ?_) (fun p q r => ?_) h
  · simp only [unitSquare, mem_ofPred_eq]
    simp [Point2D.mk]; exact ⟨h3, h4, h1, h2⟩
  · simp only [heilbronnArea]
    simp [Point2D.mk]
    rw [← abs_neg]; congr 2; ring

/-- **`H(n) ≤ 1/(n − 1)` outside convex position.** A configuration of `n ≥ 3`
points in the unit square with every triangle of area at least `b > 0` has
`b ≤ 1/(n − 1)`, unless its points form a convex chain. (With `b > 0` no three
points are on a line.) The convex case is open here: see
`docs/EXTREMAL_ROADMAP.md`. -/
theorem square_le_of_not_convex {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {x : Fin n → Point2D} (h : IsSpread unitSquare b x) :
    b ≤ 1 / (n - 1 : ℕ) ∨ ConvexChain x := by
  have hx : NoThreeCollinear x := fun i j k hij hik hjk h0 => by
    have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, h0, abs_zero, zero_div] at this
    linarith
  rcases exists_small_triangle_or_convex convex_unitSquare (by rw [volume_unitSquare]; simp) hn x
    h.1 hx with ⟨i, j, k, hij, hik, hjk, hs⟩ | hc
  · left
    rw [volume_unitSquare, ENNReal.toReal_one] at hs
    calc b ≤ heilbronnArea (x i) (x j) (x k) := h.2 i j k hij hjk hik
      _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
      _ ≤ _ := hs
  · exact Or.inr hc

/-- On a convex region of finite measure, a configuration with every triangle of
area at least `b > 0` has `b ≤ volume K / (n − 1)` unless it is a convex chain. -/
theorem le_of_not_convex {K : Set Point2D} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤) {n : ℕ}
    (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D} (h : IsSpread K b x) :
    b ≤ (volume K).toReal / (n - 1 : ℕ) ∨ ConvexChain x := by
  have hx : NoThreeCollinear x := fun i j k hij hik hjk h0 => by
    have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, h0, abs_zero, zero_div] at this
    linarith
  rcases exists_small_triangle_or_convex hK hfin hn x h.1 hx with ⟨i, j, k, hij, hik, hjk, hs⟩ | hc
  · left
    calc b ≤ heilbronnArea (x i) (x j) (x k) := h.2 i j k hij hjk hik
      _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
      _ ≤ _ := hs
  · exact Or.inr hc

/-- A convex chain in the unit square, or in the triangle, has a triangle of
area at most `8 / n²` (an ear, from the L1 perimeter `≤ 4`). -/
theorem le_of_convexChain {K : Set Point2D} (hKsq : K ⊆ unitSquare) {n : ℕ} (hn : 3 ≤ n)
    {b : ℝ} {x : Fin n → Point2D} (h : IsSpread K b x) (hc : ConvexChain x) :
    b ≤ 8 / (n : ℝ) ^ 2 := by
  obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := exists_small_triangle_of_convexChain hn hc
    (x₀ := 0) (y₀ := 0) (w := 1) (h := 1) (fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hKsq (h.1 i)
      exact ⟨h1, by simpa [Point2D.x] using h2, h3, by simpa [Point2D.y] using h4⟩)
  calc b ≤ heilbronnArea (x i) (x j) (x k) := h.2 i j k hij hjk hik
    _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
    _ ≤ (2 * (1 + 1)) ^ 2 / (2 * n ^ 2) := hs
    _ = 8 / (n : ℝ) ^ 2 := by ring

theorem unitTriangle_subset : unitTriangle ⊆ unitSquare := fun p ⟨h1, h2, h3⟩ =>
  ⟨h1, by linarith, h2, by linarith⟩

/-- **`H(n) ≤ 1/(n − 1)` for every `n ≥ 7`.** Outside convex position from the
fan plus a pocket (`n − 1` disjoint triangles); in convex position from an ear
of area at most `8/n² ≤ 1/(n − 1)`. -/
theorem square_upperBound_sub_one {n : ℕ} (hn : 7 ≤ n) :
    UpperBound unitSquare n (1 / (n - 1 : ℕ)) := by
  intro b x h
  have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  rcases le_of_not_convex convex_unitSquare (by rw [volume_unitSquare]; simp) (by omega) hb h
    with h1 | hc
  · rwa [volume_unitSquare, ENNReal.toReal_one] at h1
  · refine (le_of_convexChain subset_rfl (by omega) h hc).trans ?_
    have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-- **`Δ(n) ≤ 1/(n − 1)` for every `n ≥ 15`** (areas as fractions of the
triangle's area `1/2`). In convex position the ear bound `8/n²` is at most
`(1/2)/(n − 1)` only from `n = 15` on. -/
theorem triangle_upperBound_sub_one {n : ℕ} (hn : 15 ≤ n) :
    UpperBound unitTriangle n ((1 / (n - 1 : ℕ)) / 2) := by
  intro b x h
  have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  rcases le_of_not_convex convex_unitTriangle (by rw [volume_unitTriangle]; simp) (by omega) hb h
    with h1 | hc
  · rw [volume_unitTriangle, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h1
    calc b ≤ 1 / 2 / (n - 1 : ℕ) := h1
      _ = 1 / (n - 1 : ℕ) / 2 := by ring
  · refine (le_of_convexChain unitTriangle_subset (by omega) h hc).trans ?_
    have hnR : (15 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-- **The hull-aware bound.** On a convex region `K` of finite measure, a
configuration of `n ≥ 3` points with every triangle of area at least `b > 0`
and `h` hull vertices has `b ≤ volume K / (2n − h − 2)`. For points in convex
position (`h = n`) this is the fan's `1/(n − 2)`; each point inside the hull
adds one more triangle. -/
theorem le_of_hullCount {K : Set Point2D} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤) {n : ℕ}
    (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D} (h : IsSpread K b x) :
    b ≤ (volume K).toReal / (2 * n - hullCount x - 2 : ℕ) := by
  have hx : NoThreeCollinear x := fun i j k hij hik hjk h0 => by
    have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, h0, abs_zero, zero_div] at this
    linarith
  obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := exists_small_triangle_hull x hn hx
  have hsub : convexHull ℝ (Set.range x) ⊆ K := convexHull_min (by rintro _ ⟨i, rfl⟩; exact h.1 i) hK
  have hmono : (volume (convexHull ℝ (Set.range x))).toReal ≤ (volume K).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  calc b ≤ heilbronnArea (x i) (x j) (x k) := h.2 i j k hij hjk hik
    _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
    _ ≤ _ := hs
    _ ≤ _ := div_le_div_of_nonneg_right hmono (Nat.cast_nonneg _)

/-- `Δ(4) ≥ 1/3`: the vertices and the centroid. -/
theorem triangle_lowerBound_4 : LowerBound unitTriangle 4 ((1 / 3) / 2) := by
  refine ⟨![Point2D.mk 0 0, Point2D.mk 1 0, Point2D.mk 0 1, Point2D.mk (1 / 3) (1 / 3)], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [unitTriangle, Point2D.mk]
  · intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [heilbronnArea, Point2D.mk] <;>
      norm_num [abs_of_pos, abs_of_neg]

/-- A triangle inside the unit triangle has area at most `1/2`. -/
theorem area_le_of_unitTriangle {a b c : Point2D} (ha : a ∈ unitTriangle) (hb : b ∈ unitTriangle)
    (hc : c ∈ unitTriangle) : |orient a b c| / 2 ≤ 1 / 2 := by
  have hsub : (⟨a, b, c⟩ : Triangle).toSet ⊆ unitTriangle :=
    convexHull_min (by
      intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> assumption) convex_unitTriangle
  have := measure_mono (μ := volume) hsub
  rw [volume_toSet, volume_unitTriangle] at this
  have h := (ENNReal.ofReal_le_iff_le_toReal (by simp)).mp this
  simpa [Triangle.signedArea2] using h

/-- **`Δ(4) ≤ 1/3` when one point is in the triangle of the other three.** The
three triangles at the inner point add up to the outer one, so one of them has
at most a third of its area, which is at most the region's. -/
theorem triangle_le_of_mem_triangle {b : ℝ} {x : Fin 4 → Point2D}
    (h : IsSpread unitTriangle b x) {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hin : x l ∈ convexHull ℝ {x i, x j, x k}) : b ≤ (1 / 3) / 2 := by
  have hsum : orient (x i) (x j) (x l) + orient (x j) (x k) (x l) + orient (x k) (x i) (x l) =
      orient (x i) (x j) (x k) := by simp only [orient_def]; ring
  have hbig := area_le_of_unitTriangle (h.1 i) (h.1 j) (h.1 k)
  have h1 := h.2 i j l hij hjl hil
  have h2 := h.2 j k l hjk hkl hjl
  have h3 := h.2 k i l hik.symm hil hkl
  rw [heilbronnArea_eq_orient] at h1 h2 h3
  -- the three inner orientations share the outer one's sign
  rcases lt_trichotomy (orient (x i) (x j) (x k)) 0 with hneg | hzero | hpos
  · have hT : (⟨x i, x k, x j⟩ : Triangle).IsCCW := by
      show 0 < orient (x i) (x k) (x j); rw [orient_swap₂₃]; linarith
    have hin' : x l ∈ (⟨x i, x k, x j⟩ : Triangle).toSet := by
      simp only [Triangle.toSet]; rwa [Set.pair_comm (x k) (x j)]
    obtain ⟨c1, c2, c3⟩ := (Triangle.mem_toSet_iff_containsTest hT _).mp hin'
    simp only at c1 c2 c3
    rw [orient_swap₁₂] at c1 c2 c3
    rw [abs_of_nonpos (by linarith)] at h1 h2 h3
    rw [abs_of_neg hneg] at hbig
    nlinarith
  · have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, hzero, abs_zero, zero_div] at this
    linarith
  · obtain ⟨c1, c2, c3⟩ := (Triangle.mem_toSet_iff_containsTest (T := ⟨x i, x j, x k⟩) hpos _).mp hin
    simp only at c1 c2 c3
    rw [abs_of_nonneg c1, abs_of_nonneg c2, abs_of_nonneg c3] at *
    rw [abs_of_pos hpos] at hbig
    nlinarith

end ComputationalGeometry.Heilbronn
