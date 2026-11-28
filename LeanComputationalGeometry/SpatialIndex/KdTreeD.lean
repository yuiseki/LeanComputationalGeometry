import LeanComputationalGeometry.Space3D.Box

/-!
# k-d trees in dimension `d`: orthogonal range reporting

The `d`-dimensional generalisation of `KdTree.lean`. Points are `Fin d → ℤ`; a node splits on an
axis `a : Fin d` at its point: the left subtree holds points with coordinate `≤` the split value on
that axis, the right subtree points with coordinate `>` it (`KdTreeD.Inv`). The box is
`IBox d` from `Space3D/Box.lean` (closed, `lo hi : Fin d → ℤ`).

* `KdTreeD.mem_rangeQuery_iff`: on any tree satisfying the invariant, the range query reports
  exactly the stored points in the box, for every box, empty or degenerate ones included;
* `KdTreeD.build`: a tree from a list of points, splitting at the first point of each list and
  cycling the axes `a₀, a₀ + 1, …` mod `d` (`nextAxis`, `axesCycle_build`);
* `inv_build`, `elems_build`, `mem_rangeQuery_build`: the built tree satisfies the invariant,
  holds exactly the input points, and its range query is sound and complete.

Correctness only (membership; a point stored twice is reported twice but multiplicities are not
stated). No balance and no `O(n^(1-1/d) + k)` bound is claimed: that needs median splits.
-/

namespace ComputationalGeometry

/-- A `d`-dimensional k-d tree. -/
inductive KdTreeD (d : ℕ)
  | leaf
  | node (p : Fin d → ℤ) (axis : Fin d) (left right : KdTreeD d)

namespace KdTreeD

variable {d : ℕ}

/-- The stored points. -/
def elems : KdTreeD d → List (Fin d → ℤ)
  | leaf => []
  | node p _ l r => p :: (elems l ++ elems r)

/-- The search-tree invariant on the splitting axis of each node. -/
def Inv : KdTreeD d → Prop
  | leaf => True
  | node p a l r => (∀ q ∈ elems l, q a ≤ p a) ∧ (∀ q ∈ elems r, p a < q a) ∧ Inv l ∧ Inv r

/-- The stored points in the box, pruning the sides the box cannot reach. -/
def rangeQuery : KdTreeD d → IBox d → List (Fin d → ℤ)
  | leaf, _ => []
  | node p a l r, B =>
    (if B.Mem p then [p] else []) ++
      ((if B.lo a ≤ p a then rangeQuery l B else []) ++
        (if p a < B.hi a then rangeQuery r B else []))

/-- **Correctness of range reporting** on any tree with the invariant. -/
theorem mem_rangeQuery_iff : ∀ (t : KdTreeD d), t.Inv → ∀ (B : IBox d) (q : Fin d → ℤ),
    q ∈ t.rangeQuery B ↔ q ∈ t.elems ∧ B.Mem q
  | leaf, _, _, _ => by simp [rangeQuery, elems]
  | node p a l r, ⟨hl, hr, il, ir⟩, B, q => by
    have ihl := mem_rangeQuery_iff l il B q
    have ihr := mem_rangeQuery_iff r ir B q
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
        have hb := hq a
        have := hl q h
        rw [ite_eq_left (by omega)]
        exact ihl.mpr ⟨h, hq⟩
      · right; right
        have hb := hq a
        have := hr q h
        rw [ite_eq_left (by omega)]
        exact ihr.mpr ⟨h, hq⟩

/-- The next axis, cyclically: `a + 1 mod d`. -/
def nextAxis (a : Fin d) : Fin d := ⟨(a.val + 1) % d, Nat.mod_lt _ (by have := a.isLt; omega)⟩

/-- Build with fuel, cycling the axis. -/
def buildF : ℕ → Fin d → List (Fin d → ℤ) → KdTreeD d
  | 0, _, _ => leaf
  | _ + 1, _, [] => leaf
  | f + 1, a, p :: rest =>
    node p a (buildF f (nextAxis a) (rest.filter fun q => decide (q a ≤ p a)))
      (buildF f (nextAxis a) (rest.filter fun q => decide (p a < q a)))

/-- Build a `d`-dimensional k-d tree, splitting first on axis `a₀`. -/
def build (a₀ : Fin d) (ps : List (Fin d → ℤ)) : KdTreeD d := buildF ps.length a₀ ps

theorem elems_buildF : ∀ (f : ℕ) (a : Fin d) (ps : List (Fin d → ℤ)), ps.length ≤ f →
    ∀ q, q ∈ (buildF f a ps).elems ↔ q ∈ ps
  | 0, _, ps, hf, q => by
    have : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [buildF, elems]
  | _ + 1, _, [], _, q => by simp [buildF, elems]
  | f + 1, a, p :: rest, hf, q => by
    have h1 := List.length_filter_le (fun q => decide (q a ≤ p a)) rest
    have h2 := List.length_filter_le (fun q => decide (p a < q a)) rest
    simp only [List.length_cons] at hf
    have e1 := elems_buildF f (nextAxis a) (rest.filter fun q => decide (q a ≤ p a)) (by omega) q
    have e2 := elems_buildF f (nextAxis a) (rest.filter fun q => decide (p a < q a)) (by omega) q
    simp only [buildF, elems, List.mem_cons, List.mem_append, e1, e2, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hc : q a ≤ p a
        · exact Or.inr (Or.inl ⟨h, hc⟩)
        · exact Or.inr (Or.inr ⟨h, by omega⟩)

theorem inv_buildF : ∀ (f : ℕ) (a : Fin d) (ps : List (Fin d → ℤ)), ps.length ≤ f →
    (buildF f a ps).Inv
  | 0, _, _, _ => trivial
  | _ + 1, _, [], _ => trivial
  | f + 1, a, p :: rest, hf => by
    have h1 := List.length_filter_le (fun q => decide (q a ≤ p a)) rest
    have h2 := List.length_filter_le (fun q => decide (p a < q a)) rest
    simp only [List.length_cons] at hf
    refine ⟨fun q hq => ?_, fun q hq => ?_, inv_buildF f _ _ (by omega),
      inv_buildF f _ _ (by omega)⟩
    · rw [elems_buildF f _ _ (by omega)] at hq
      simpa using (List.mem_filter.mp hq).2
    · rw [elems_buildF f _ _ (by omega)] at hq
      simpa using (List.mem_filter.mp hq).2

theorem inv_build (a₀ : Fin d) (ps : List (Fin d → ℤ)) : (build a₀ ps).Inv :=
  inv_buildF _ _ _ le_rfl

theorem elems_build (a₀ : Fin d) (ps : List (Fin d → ℤ)) (q : Fin d → ℤ) :
    q ∈ (build a₀ ps).elems ↔ q ∈ ps :=
  elems_buildF _ _ _ le_rfl q

/-- **Range reporting on a built tree** reports exactly the input points in the box. -/
theorem mem_rangeQuery_build (a₀ : Fin d) (ps : List (Fin d → ℤ)) (B : IBox d) (q : Fin d → ℤ) :
    q ∈ (build a₀ ps).rangeQuery B ↔ q ∈ ps ∧ B.Mem q := by
  rw [mem_rangeQuery_iff _ (inv_build a₀ ps), elems_build]

/-- The splitting axes start at `a` at the root and advance by `nextAxis` at each level. -/
def AxesCycle : KdTreeD d → Fin d → Prop
  | leaf, _ => True
  | node _ a l r, a' => a = a' ∧ AxesCycle l (nextAxis a) ∧ AxesCycle r (nextAxis a)

theorem axesCycle_buildF : ∀ (f : ℕ) (a : Fin d) (ps : List (Fin d → ℤ)),
    (buildF f a ps).AxesCycle a
  | 0, _, _ => trivial
  | _ + 1, _, [] => trivial
  | _ + 1, _, _ :: _ => ⟨rfl, axesCycle_buildF _ _ _, axesCycle_buildF _ _ _⟩

theorem axesCycle_build (a₀ : Fin d) (ps : List (Fin d → ℤ)) : (build a₀ ps).AxesCycle a₀ :=
  axesCycle_buildF _ _ _

end KdTreeD

end ComputationalGeometry
