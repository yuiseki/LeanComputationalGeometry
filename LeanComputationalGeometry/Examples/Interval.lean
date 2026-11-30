import LeanComputationalGeometry.Interval.BranchBound
import LeanComputationalGeometry.Extremal.Configuration

/-!
# Examples: interval arithmetic and branch and bound

Every `decide +kernel` below runs the rational checker in Lean's kernel; the
soundness theorems turn its `true` into a statement about all real points of
the box.
-/

namespace ComputationalGeometry.Interval

open IExpr

/-- `x² − x + 3/10`, minimum `1/20` at `x = 1/2`. -/
def e1 : IExpr 1 := add (sub (sq (var 0)) (var 0)) (const (3 / 10))

/-- Without subdivision the interval bound is negative. -/
example : (e1.ieval fun _ => ⟨0, 1⟩).lo = -7 / 10 := by decide +kernel

/-- Subdivision proves positivity on `[0, 1]`. -/
example : provePos e1 6 (fun _ => ⟨0, 1⟩) = true := by decide +kernel

example : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < x ^ 2 - x + 3 / 10 := by
  intro x h0 h1
  have := provePos_sound e1 6 (fun _ => ⟨0, 1⟩) (by decide +kernel) (fun _ => x)
    (fun _ => ⟨by simpa using h0, by simpa using h1⟩)
  simpa [e1, eval, sub, sub_eq_add_neg, add_assoc] using this

/-- `x² − x` has minimum `−1/4`: no depth proves it positive, and the point
`x = 1/2` refutes it. -/
def e2 : IExpr 1 := sub (sq (var 0)) (var 0)

example : provePos e2 8 (fun _ => ⟨0, 1⟩) = false := by decide +kernel

example : provePos e2 20 (fun _ => ⟨0, 1⟩) = false :=
  provePos_false_of_point e2 20 (x := fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩)
    (by norm_num [e2, eval, sub])

/-- A bracket of the minimum `−1/4` of `x² − x` on `[0, 1]`: the lower bound
improves with depth (`−17/64` at depth 6, `−257/1024` at depth 10). -/
example : lowerBound e2 6 (fun _ => ⟨0, 1⟩) = -17 / 64 := by decide +kernel
example : lowerBound e2 10 (fun _ => ⟨0, 1⟩) = -257 / 1024 := by decide +kernel
example : upperAt e2 (fun _ => 1 / 2) = -1 / 4 := by decide +kernel

/-- Subdivision cures the dependency problem: `x − x + 1/10 > 0`. -/
def e3 : IExpr 1 := add (sub (var 0) (var 0)) (const (1 / 10))

example : provePos e3 0 (fun _ => ⟨0, 1⟩) = false := by decide +kernel
example : provePos e3 5 (fun _ => ⟨0, 1⟩) = true := by decide +kernel

/-- Two variables: `x² − x y + y² + 1/10 > 0` on `[−1, 1]²`. -/
def e4 : IExpr 2 := add (add (sub (sq (var 0)) (mul (var 0) (var 1))) (sq (var 1))) (const (1 / 10))

example : provePos e4 10 (fun _ => ⟨-1, 1⟩) = true := by decide +kernel

/-- **Robust separation**: every point of `[0, 1/10]²` and every point of
`[1, 11/10] × [0, 1/10]` are at squared distance more than `4/5`. -/
def sepExpr : IExpr 4 :=
  sub (add (sq (sub (var 0) (var 2))) (sq (sub (var 1) (var 3)))) (const (4 / 5))

def sepBox : Fin 4 → Ival := ![⟨0, 1 / 10⟩, ⟨0, 1 / 10⟩, ⟨1, 11 / 10⟩, ⟨0, 1 / 10⟩]

example : provePos sepExpr 0 sepBox = true := by decide +kernel

end ComputationalGeometry.Interval
