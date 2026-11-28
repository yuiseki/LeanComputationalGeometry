import LeanComputationalGeometry.Exact

/-!
# k-d trees: orthogonal range reporting

A 2-d tree stores integer points; each node splits on `x` or on `y` (alternating) at its point:
the left subtree holds points with coordinate `≤` the split value, the right subtree points with
coordinate `>` it (`KdTree.Inv`). A range query for the axis-parallel rectangle
`[x₁, x₂] × [y₁, y₂]` reports the node's point if it is inside and descends into a side only if
the rectangle reaches it.

* `KdTree.build`: a tree from a list of points (each node split at its first point);
* `inv_build`, `elems_build`: it satisfies the invariant and holds exactly the input points;
* `mem_rangeQuery_iff`, `mem_rangeQuery_build`: the query reports exactly the stored points in
  the rectangle, for every rectangle, empty or degenerate ones included.

Correctness only: the `O(√n + k)` bound needs median splits and is not formalised.
-/

namespace ComputationalGeometry

/-- A closed axis-parallel rectangle `[x₁, x₂] × [y₁, y₂]`. -/
structure IRect where
  x₁ : ℤ
  x₂ : ℤ
  y₁ : ℤ
  y₂ : ℤ
  deriving DecidableEq, Repr

/-- `p` lies in the rectangle. -/
def IRect.Mem (R : IRect) (p : IPoint) : Prop := R.x₁ ≤ p.x ∧ p.x ≤ R.x₂ ∧ R.y₁ ≤ p.y ∧ p.y ≤ R.y₂

instance (R : IRect) (p : IPoint) : Decidable (R.Mem p) := by unfold IRect.Mem; infer_instance

/-- The coordinate used for splitting: `x` when `onX`, else `y`. -/
def coord (onX : Bool) (p : IPoint) : ℤ := if onX then p.x else p.y

/-- The rectangle's bounds on the splitting axis. -/
def IRect.lo (R : IRect) (onX : Bool) : ℤ := if onX then R.x₁ else R.y₁
def IRect.hi (R : IRect) (onX : Bool) : ℤ := if onX then R.x₂ else R.y₂

theorem IRect.mem_bounds {R : IRect} {p : IPoint} (h : R.Mem p) (onX : Bool) :
    R.lo onX ≤ coord onX p ∧ coord onX p ≤ R.hi onX := by
  unfold IRect.Mem at h; cases onX <;> simp [IRect.lo, IRect.hi, coord] <;> omega

/-- A 2-d tree. -/
inductive KdTree
  | leaf
  | node (p : IPoint) (onX : Bool) (left right : KdTree)

namespace KdTree

def elems : KdTree → List IPoint
  | leaf => []
  | node p _ l r => p :: (elems l ++ elems r)

def Inv : KdTree → Prop
  | leaf => True
  | node p onX l r => (∀ q ∈ elems l, coord onX q ≤ coord onX p) ∧
      (∀ q ∈ elems r, coord onX p < coord onX q) ∧ Inv l ∧ Inv r

/-- The stored points in the rectangle. -/
def rangeQuery : KdTree → IRect → List IPoint
  | leaf, _ => []
  | node p onX l r, R =>
    (if R.Mem p then [p] else []) ++
      ((if R.lo onX ≤ coord onX p then rangeQuery l R else []) ++
        (if coord onX p < R.hi onX then rangeQuery r R else []))

/-- **Correctness of range reporting.** -/
theorem mem_rangeQuery_iff : ∀ (t : KdTree), t.Inv → ∀ (R : IRect) (q : IPoint),
    q ∈ t.rangeQuery R ↔ q ∈ t.elems ∧ R.Mem q
  | leaf, _, _, _ => by simp [rangeQuery, elems]
  | node p onX l r, ⟨hl, hr, il, ir⟩, R, q => by
    have ihl := mem_rangeQuery_iff l il R q
    have ihr := mem_rangeQuery_iff r ir R q
    simp only [rangeQuery, elems, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · split_ifs at h with hp
        · simp at h; subst h; exact ⟨Or.inl rfl, hp⟩
        · simp at h
      · split_ifs at h
        · obtain ⟨h1, h2⟩ := ihl.mp h; exact ⟨Or.inr (Or.inl h1), h2⟩
        · simp at h
      · split_ifs at h
        · obtain ⟨h1, h2⟩ := ihr.mp h; exact ⟨Or.inr (Or.inr h1), h2⟩
        · simp at h
    · rintro ⟨h | h | h, hq⟩
      · subst h; left; simp [hq]
      · right; left
        have hb := IRect.mem_bounds hq onX
        have := hl q h
        rw [ite_eq_left (by omega)]
        exact ihl.mpr ⟨h, hq⟩
      · right; right
        have hb := IRect.mem_bounds hq onX
        have := hr q h
        rw [ite_eq_left (by omega)]
        exact ihr.mpr ⟨h, hq⟩

/-- Build a tree with fuel, alternating the axis. -/
def buildF : ℕ → Bool → List IPoint → KdTree
  | 0, _, _ => leaf
  | _ + 1, _, [] => leaf
  | f + 1, onX, p :: rest =>
    node p onX (buildF f (!onX) (rest.filter fun q => decide (coord onX q ≤ coord onX p)))
      (buildF f (!onX) (rest.filter fun q => decide (coord onX p < coord onX q)))

/-- Build a 2-d tree, splitting first on `x`. -/
def build (ps : List IPoint) : KdTree := buildF ps.length true ps

theorem elems_buildF : ∀ (f : ℕ) (onX : Bool) (ps : List IPoint), ps.length ≤ f →
    ∀ q, q ∈ (buildF f onX ps).elems ↔ q ∈ ps
  | 0, _, ps, hf, q => by
    have : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [buildF, elems]
  | _ + 1, _, [], _, q => by simp [buildF, elems]
  | f + 1, onX, p :: rest, hf, q => by
    have h1 := List.length_filter_le (fun q => decide (coord onX q ≤ coord onX p)) rest
    have h2 := List.length_filter_le (fun q => decide (coord onX p < coord onX q)) rest
    simp only [List.length_cons] at hf
    have e1 := elems_buildF f (!onX)
      (rest.filter fun q => decide (coord onX q ≤ coord onX p)) (by omega) q
    have e2 := elems_buildF f (!onX)
      (rest.filter fun q => decide (coord onX p < coord onX q)) (by omega) q
    simp only [buildF, elems, List.mem_cons, List.mem_append, e1, e2, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hc : coord onX q ≤ coord onX p
        · exact Or.inr (Or.inl ⟨h, hc⟩)
        · exact Or.inr (Or.inr ⟨h, by omega⟩)

theorem inv_buildF : ∀ (f : ℕ) (onX : Bool) (ps : List IPoint), ps.length ≤ f →
    (buildF f onX ps).Inv
  | 0, _, _, _ => trivial
  | _ + 1, _, [], _ => trivial
  | f + 1, onX, p :: rest, hf => by
    have h1 := List.length_filter_le (fun q => decide (coord onX q ≤ coord onX p)) rest
    have h2 := List.length_filter_le (fun q => decide (coord onX p < coord onX q)) rest
    simp only [List.length_cons] at hf
    refine ⟨fun q hq => ?_, fun q hq => ?_, inv_buildF f _ _ (by omega), inv_buildF f _ _ (by omega)⟩
    · rw [elems_buildF f _ _ (by omega)] at hq
      simpa using (List.mem_filter.mp hq).2
    · rw [elems_buildF f _ _ (by omega)] at hq
      simpa using (List.mem_filter.mp hq).2

theorem inv_build (ps : List IPoint) : (build ps).Inv := inv_buildF _ _ _ le_rfl

theorem elems_build (ps : List IPoint) (q : IPoint) : q ∈ (build ps).elems ↔ q ∈ ps :=
  elems_buildF _ _ _ le_rfl q

/-- **Range reporting on a built tree** reports exactly the input points in the rectangle. -/
theorem mem_rangeQuery_build (ps : List IPoint) (R : IRect) (q : IPoint) :
    q ∈ (build ps).rangeQuery R ↔ q ∈ ps ∧ R.Mem q := by
  rw [mem_rangeQuery_iff _ (inv_build ps), elems_build]

end KdTree

end ComputationalGeometry
