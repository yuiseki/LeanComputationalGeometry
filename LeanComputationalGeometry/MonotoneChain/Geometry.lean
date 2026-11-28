import LeanComputationalGeometry.ExactHull

/-!
# Geometry behind the monotone chain

Seen from a point `o`, the points lexicographically after `o` lie in the half-plane
`H = {x > 0} ∪ {x = 0, y > 0}` around `o`, and on `H` the cross product orders directions: it is
transitive (`cross_trans`, `cross_trans_strict`). Every step of Andrew's monotone chain rests on
one of three consequences of this:

* `orient_pop`: popping the top `b` of the stack (because `p` is not strictly to the left of
  `a → b`) keeps every point after `a` on the left of `a → p`;
* `orient_push_before`: when the stack stops at a strict left turn `a → b → p`, every point
  before `b` on the left of `a → b` is on the left of `b → p`;
* `orient_propagate`: a strict left turn at the top of a convex chain propagates down the chain.

`lexLt` is the strict lexicographic order on integer points; `lexLe` (in `ExactHull.lean`) is its
reflexive closure (`lexLe_iff`).
-/

namespace ComputationalGeometry

/-- Strict lexicographic order: by `x`, then by `y`. -/
def lexLt (a b : IPoint) : Prop := a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y)

instance (a b : IPoint) : Decidable (lexLt a b) := by unfold lexLt; infer_instance

theorem lexLe_iff (a b : IPoint) : lexLe a b = true ↔ lexLt a b ∨ a = b := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  simp only [lexLe, lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    IPoint.mk.injEq]
  omega

theorem lexLt_irrefl (a : IPoint) : ¬ lexLt a a := by unfold lexLt; omega

theorem lexLt_trans {a b c : IPoint} (h₁ : lexLt a b) (h₂ : lexLt b c) : lexLt a c := by
  unfold lexLt at *; omega

theorem lexLt_asymm {a b : IPoint} (h : lexLt a b) : ¬ lexLt b a := by unfold lexLt at *; omega

theorem lexLt_trichotomy (a b : IPoint) : lexLt a b ∨ a = b ∨ lexLt b a := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  simp only [lexLt, IPoint.mk.injEq]
  omega

/-! ## Transitivity of the cross product on a half-plane -/

/-- `(u₁, u₂)` lies in the closed half-plane `{x > 0} ∪ {x = 0, y ≥ 0}`. -/
def InH (u₁ u₂ : ℤ) : Prop := 0 < u₁ ∨ (u₁ = 0 ∧ 0 ≤ u₂)

/-- `(u₁, u₂)` lies in the half-plane `{x > 0} ∪ {x = 0, y > 0}`. -/
def InHs (u₁ u₂ : ℤ) : Prop := 0 < u₁ ∨ (u₁ = 0 ∧ 0 < u₂)

theorem cross_trans {u₁ u₂ v₁ v₂ w₁ w₂ : ℤ} (hu : InH u₁ u₂) (hv : InHs v₁ v₂) (hw : InH w₁ w₂)
    (h₁ : 0 ≤ u₁ * v₂ - u₂ * v₁) (h₂ : 0 ≤ v₁ * w₂ - v₂ * w₁) : 0 ≤ u₁ * w₂ - u₂ * w₁ := by
  have key : v₁ * (u₁ * w₂ - u₂ * w₁) = (u₁ * v₂ - u₂ * v₁) * w₁ + (v₁ * w₂ - v₂ * w₁) * u₁ := by
    ring
  unfold InH InHs at *
  rcases hv with hv | ⟨hv0, hv⟩
  · have hu1 : 0 ≤ u₁ := by omega
    have hw1 : 0 ≤ w₁ := by omega
    have : 0 ≤ v₁ * (u₁ * w₂ - u₂ * w₁) := by rw [key]; positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  · subst hv0
    have hw0 : w₁ = 0 := by
      rcases hw with hw | ⟨hw, -⟩
      · nlinarith
      · exact hw
    subst hw0
    rcases hw with hw | ⟨-, hw2⟩
    · omega
    rcases hu with hu | ⟨hu0, -⟩
    · nlinarith
    · subst hu0; simp

theorem cross_trans_strict {u₁ u₂ v₁ v₂ w₁ w₂ : ℤ} (hu : InHs u₁ u₂) (hv : InHs v₁ v₂)
    (hw : InHs w₁ w₂) (h₁ : 0 < u₁ * v₂ - u₂ * v₁) (h₂ : 0 < v₁ * w₂ - v₂ * w₁) :
    0 < u₁ * w₂ - u₂ * w₁ := by
  have key : v₁ * (u₁ * w₂ - u₂ * w₁) = (u₁ * v₂ - u₂ * v₁) * w₁ + (v₁ * w₂ - v₂ * w₁) * u₁ := by
    ring
  unfold InHs at *
  rcases hv with hv | ⟨hv0, hv⟩
  · rcases hu with hu | ⟨hu0, hu⟩ <;> rcases hw with hw | ⟨hw0, hw⟩
    · have : 0 < v₁ * (u₁ * w₂ - u₂ * w₁) := by rw [key]; positivity
      by_contra hneg; push Not at hneg; nlinarith
    · subst hw0
      have : 0 < v₁ * (u₁ * w₂ - u₂ * 0) := by rw [key]; nlinarith
      by_contra hneg; push Not at hneg; nlinarith
    · subst hu0
      have : 0 < v₁ * (0 * w₂ - u₂ * w₁) := by rw [key]; nlinarith
      by_contra hneg; push Not at hneg; nlinarith
    · subst hu0; subst hw0; nlinarith
  · subst hv0
    rcases hw with hw | ⟨hw0, hw⟩
    · nlinarith
    · subst hw0; nlinarith

/-! ## The three steps -/

private theorem inHs_of_lexLt {a b : IPoint} (h : lexLt a b) : InHs (b.x - a.x) (b.y - a.y) := by
  unfold lexLt at h; unfold InHs; omega

private theorem inH_of_lexLt_or_eq {a b : IPoint} (h : lexLt a b ∨ a = b) :
    InH (b.x - a.x) (b.y - a.y) := by
  rcases h with h | rfl
  · unfold lexLt at h; unfold InH; omega
  · unfold InH; omega

/-- Popping `b`: if `p` is not strictly left of `a → b`, every point `q` after `a` that is left of
`a → b` is left of `a → p`. -/
theorem orient_pop {a b p q : IPoint} (hab : lexLt a b) (hap : lexLt a p) (haq : lexLt a q ∨ a = q)
    (hq : 0 ≤ orientI a b q) (hp : orientI a b p ≤ 0) : 0 ≤ orientI a p q := by
  have := cross_trans (inH_of_lexLt_or_eq (Or.inl hap)) (inHs_of_lexLt hab)
    (inH_of_lexLt_or_eq haq) (by unfold orientI at hp; linarith) (by unfold orientI at hq; linarith)
  unfold orientI; linarith

/-- Pushing `p` after a strict left turn `a → b → p`: every point `q` before `b` that is left of
`a → b` is left of `b → p`. -/
theorem orient_push_before {a b p q : IPoint} (hab : lexLt a b) (hbp : lexLt b p) (hqb : lexLt q b)
    (hp : 0 < orientI a b p) (hq : 0 ≤ orientI a b q) : 0 ≤ orientI b p q := by
  -- seen from `b`: `b - q`, `b - a` and `p - b` all lie in `H`
  have hu : InH (b.x - q.x) (b.y - q.y) := by unfold lexLt at hqb; unfold InH; omega
  have hv : InHs (b.x - a.x) (b.y - a.y) := inHs_of_lexLt hab
  have hw : InH (p.x - b.x) (p.y - b.y) := inH_of_lexLt_or_eq (Or.inl hbp)
  have := cross_trans hu hv hw (by unfold orientI at hq; nlinarith) (by unfold orientI at hp; nlinarith)
  unfold orientI; nlinarith

/-- A strict left turn `b → c → p` after a strict left turn `a → b → c` gives a strict left turn
`a → b → p`. -/
theorem orient_propagate {a b c p : IPoint} (hab : lexLt a b) (hbc : lexLt b c) (hbp : lexLt b p)
    (hturn : 0 < orientI a b c) (hp : 0 < orientI b c p) : 0 < orientI a b p := by
  have := cross_trans_strict (inHs_of_lexLt hab) (inHs_of_lexLt hbc) (inHs_of_lexLt hbp)
    (by unfold orientI at hturn; nlinarith) (by unfold orientI at hp; nlinarith)
  unfold orientI; nlinarith

end ComputationalGeometry
