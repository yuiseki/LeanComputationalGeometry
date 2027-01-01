import LeanComputationalGeometry.Point
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# How many grid cells a segment meets

Programs that cut a line at the cells of a grid, such as map tiles, need to know in advance how many pieces an edge
can give. **A segment from cell `(i, j)` to cell `(i', j')` meets at most `|i' - i| + |j' - j| + 1` cells**
(`ncard_cellsOf_le`), whatever its slope, also through corners and along grid lines. The cells are half open,
`⌊x⌋ = i` and `⌊y⌋ = j`.

The reason is that along the segment both indices move in one direction only, so that the distance
`|i - i₀| + |j - j₀|` from the first cell tells the cells apart (`injOn_steps`).

The bound is attained and need not be attained: see `Examples/GridWalk.lean`. Nothing is said about a program that
walks through the cells, nor about rounding.
-/

namespace ComputationalGeometry.GridWalk

open Point2D Set

/-- The cell of a point. -/
noncomputable def cell (p : Point2D) : ℤ × ℤ := (⌊p.x⌋, ⌊p.y⌋)

/-- The point at the fraction `t` of the way from `p` to `q`. -/
noncomputable def along (p q : Point2D) (t : ℝ) : Point2D := p + t • (q - p)

/-- The cells that the segment meets. -/
def cellsOf (p q : Point2D) : Set (ℤ × ℤ) := (fun t => cell (along p q t)) '' Icc 0 1

/-- The number of steps between two cells. -/
def steps (c c' : ℤ × ℤ) : ℕ := (c'.1 - c.1).natAbs + (c'.2 - c.2).natAbs

/-- Along a segment an index moves in one direction only. -/
theorem floor_between (a b : ℝ) {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') (h1 : t' ≤ 1) :
    (⌊a⌋ ≤ ⌊a + t * (b - a)⌋ ∧ ⌊a + t * (b - a)⌋ ≤ ⌊a + t' * (b - a)⌋ ∧
      ⌊a + t' * (b - a)⌋ ≤ ⌊b⌋) ∨
    (⌊b⌋ ≤ ⌊a + t' * (b - a)⌋ ∧ ⌊a + t' * (b - a)⌋ ≤ ⌊a + t * (b - a)⌋ ∧
      ⌊a + t * (b - a)⌋ ≤ ⌊a⌋) := by
  rcases le_total a b with hab | hab
  · exact Or.inl ⟨Int.floor_le_floor (by nlinarith), Int.floor_le_floor (by nlinarith),
      Int.floor_le_floor (by nlinarith)⟩
  · exact Or.inr ⟨Int.floor_le_floor (by nlinarith), Int.floor_le_floor (by nlinarith),
      Int.floor_le_floor (by nlinarith)⟩

theorem cell_along (p q : Point2D) (t : ℝ) :
    cell (along p q t) = (⌊p.x + t * (q.x - p.x)⌋, ⌊p.y + t * (q.y - p.y)⌋) := by
  simp [cell, along]

/-- The distance from the first cell tells the cells of a segment apart. -/
theorem injOn_steps (p q : Point2D) : InjOn (steps (cell p)) (cellsOf p q) := by
  have key : ∀ t t', 0 ≤ t → t ≤ t' → t' ≤ 1 →
      steps (cell p) (cell (along p q t)) = steps (cell p) (cell (along p q t')) →
      cell (along p q t) = cell (along p q t') := fun t t' h0 h h1 he => by
    have hx := floor_between p.x q.x h0 h h1
    have hy := floor_between p.y q.y h0 h h1
    rw [cell_along, cell_along] at he ⊢
    simp only [steps, cell] at he
    ext <;> simp only <;> omega
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
  rcases le_total t t' with h | h
  · exact key t t' ht.1 h ht'.2 he
  · exact (key t' t ht'.1 h ht.2 he.symm).symm

theorem steps_le (p q : Point2D) : ∀ c ∈ cellsOf p q, steps (cell p) c ≤ steps (cell p) (cell q) := by
  rintro _ ⟨t, ht, rfl⟩
  have hx := floor_between p.x q.x ht.1 le_rfl ht.2
  have hy := floor_between p.y q.y ht.1 le_rfl ht.2
  change steps (cell p) (cell (along p q t)) ≤ _
  rw [cell_along]
  simp only [steps, cell]
  omega

theorem mapsTo_steps (p q : Point2D) :
    MapsTo (steps (cell p)) (cellsOf p q) (Finset.range (steps (cell p) (cell q) + 1)) :=
  fun c hc => by simpa using Nat.lt_succ_of_le (steps_le p q c hc)

theorem finite_cellsOf (p q : Point2D) : (cellsOf p q).Finite :=
  Set.Finite.of_injOn (mapsTo_steps p q) (injOn_steps p q) (Finset.finite_toSet _)

/-- **A segment meets at most `|Δi| + |Δj| + 1` cells.** -/
theorem ncard_cellsOf_le (p q : Point2D) :
    (cellsOf p q).ncard ≤ (⌊q.x⌋ - ⌊p.x⌋).natAbs + (⌊q.y⌋ - ⌊p.y⌋).natAbs + 1 := by
  have := Set.ncard_le_ncard_of_injOn _ (mapsTo_steps p q) (injOn_steps p q) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

end ComputationalGeometry.GridWalk
