import LeanComputationalGeometry.Extremal
import LeanComputationalGeometry.Extremal.Fan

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

end ComputationalGeometry.Heilbronn
