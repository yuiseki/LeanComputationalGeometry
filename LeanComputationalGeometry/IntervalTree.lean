import LeanComputationalGeometry.GreedyStab

/-!
# Interval trees: stabbing queries

A centered interval tree stores closed integer intervals `⟨l, r⟩`: each node has a center `c`,
the intervals containing `c`, a left subtree of intervals entirely left of `c` (`r < c`) and a
right subtree of intervals entirely right of it (`c < l`) (`IvTree.Inv`). A stabbing query for
`x` reports the node's intervals containing `x` and descends to one side only.

* `IvTree.build`: builds a tree from a list, centring each node at the left end of an interval of
  that node, so every node holds at least one interval and the recursion ends;
* `inv_build`, `elems_build`: the built tree satisfies the invariant and holds exactly the input
  intervals;
* `mem_query_iff`: on a tree satisfying the invariant, the query reports exactly the stored
  intervals containing `x`.

The query is correct for every tree with the invariant; the `O(log n + k)` bound needs balanced
centres (medians) and sorted node lists, and is not formalised.
-/

namespace ComputationalGeometry

/-- A centered interval tree. -/
inductive IvTree
  | leaf
  | node (c : ℤ) (here : List IPoint) (left right : IvTree)

namespace IvTree

/-- The intervals stored in the tree. -/
def elems : IvTree → List IPoint
  | leaf => []
  | node _ here l r => here ++ elems l ++ elems r

/-- The invariant: every interval at a node contains its centre, and the subtrees hold intervals
strictly left and strictly right of it. -/
def Inv : IvTree → Prop
  | leaf => True
  | node c here l r =>
    (∀ I ∈ here, InIv c I) ∧ (∀ I ∈ elems l, I.y < c) ∧ (∀ I ∈ elems r, c < I.x) ∧ Inv l ∧ Inv r

instance (x : ℤ) (I : IPoint) : Decidable (InIv x I) := by unfold InIv; infer_instance

/-- The intervals containing `x`. -/
def query : IvTree → ℤ → List IPoint
  | leaf, _ => []
  | node c here l r, x =>
    here.filter (fun I => decide (InIv x I)) ++
      (if x < c then query l x else if c < x then query r x else [])

/-- **Correctness of the stabbing query.** -/
theorem mem_query_iff : ∀ (t : IvTree), t.Inv → ∀ (x : ℤ) (I : IPoint),
    I ∈ t.query x ↔ I ∈ t.elems ∧ InIv x I
  | leaf, _, _, _ => by simp [query, elems]
  | node c here l r, ⟨hhere, hl, hr, il, ir⟩, x, I => by
    have ihl := mem_query_iff l il x I
    have ihr := mem_query_iff r ir x I
    simp only [query, elems, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨Or.inl (Or.inl h1), h2⟩
      · split_ifs at h with h1 h2
        · obtain ⟨h3, h4⟩ := ihl.mp h; exact ⟨Or.inl (Or.inr h3), h4⟩
        · obtain ⟨h3, h4⟩ := ihr.mp h; exact ⟨Or.inr h3, h4⟩
        · simp at h
    · rintro ⟨(h1 | h1) | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · have := hl I h1
        unfold InIv at h2
        right
        rw [ite_eq_left (by omega)]
        exact ihl.mpr ⟨h1, h2⟩
      · have := hr I h1
        unfold InIv at h2
        right
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact ihr.mpr ⟨h1, h2⟩

/-- Build a tree, with fuel. -/
def buildF : ℕ → List IPoint → IvTree
  | 0, _ => leaf
  | _ + 1, [] => leaf
  | f + 1, I :: rest =>
    let c := I.x
    let all := I :: rest
    node c (all.filter fun J => decide (InIv c J))
      (buildF f (all.filter fun J => decide (J.y < c)))
      (buildF f (all.filter fun J => decide (c < J.x)))

/-- Build a tree from a list of intervals. -/
def build (Is : List IPoint) : IvTree := buildF Is.length Is

theorem elems_buildF : ∀ (f : ℕ) (Is : List IPoint), Is.length ≤ f → (∀ I ∈ Is, I.x ≤ I.y) →
    ∀ J, J ∈ (buildF f Is).elems ↔ J ∈ Is
  | 0, Is, hf, _, J => by
    have : Is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [buildF, elems]
  | _ + 1, [], _, _, J => by simp [buildF, elems]
  | f + 1, I :: rest, hf, hne, J => by
    have hI := hne I (List.mem_cons_self ..)
    -- both sides lose `I`, which sits at the node
    have hlen₁ : ((I :: rest).filter fun J => decide (J.y < I.x)).length ≤ f := by
      rw [List.filter_cons_of_neg (by simp; omega)]
      have := List.length_filter_le (fun J => decide (J.y < I.x)) rest
      simp at hf; omega
    have hlen₂ : ((I :: rest).filter fun J => decide (I.x < J.x)).length ≤ f := by
      rw [List.filter_cons_of_neg (by simp)]
      have := List.length_filter_le (fun J => decide (I.x < J.x)) rest
      simp at hf; omega
    have ih₁ := elems_buildF f _ hlen₁ (fun K hK => hne K (List.mem_filter.mp hK).1) J
    have ih₂ := elems_buildF f _ hlen₂ (fun K hK => hne K (List.mem_filter.mp hK).1) J
    simp only [buildF, elems, List.mem_append, ih₁, ih₂, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
    · intro h
      have hJ := hne J h
      unfold InIv
      by_cases h1 : J.y < I.x
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · by_cases h2 : I.x < J.x
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inl ⟨h, by omega, by omega⟩)

theorem inv_buildF : ∀ (f : ℕ) (Is : List IPoint), Is.length ≤ f → (∀ I ∈ Is, I.x ≤ I.y) →
    (buildF f Is).Inv
  | 0, _, _, _ => trivial
  | _ + 1, [], _, _ => trivial
  | f + 1, I :: rest, hf, hne => by
    have hI := hne I (List.mem_cons_self ..)
    have hlen₁ : ((I :: rest).filter fun J => decide (J.y < I.x)).length ≤ f := by
      rw [List.filter_cons_of_neg (by simp; omega)]
      have := List.length_filter_le (fun J => decide (J.y < I.x)) rest
      simp at hf; omega
    have hlen₂ : ((I :: rest).filter fun J => decide (I.x < J.x)).length ≤ f := by
      rw [List.filter_cons_of_neg (by simp)]
      have := List.length_filter_le (fun J => decide (I.x < J.x)) rest
      simp at hf; omega
    have hne₁ : ∀ K ∈ (I :: rest).filter fun J => decide (J.y < I.x), K.x ≤ K.y :=
      fun K hK => hne K (List.mem_filter.mp hK).1
    have hne₂ : ∀ K ∈ (I :: rest).filter fun J => decide (I.x < J.x), K.x ≤ K.y :=
      fun K hK => hne K (List.mem_filter.mp hK).1
    refine ⟨fun J hJ => ?_, fun J hJ => ?_, fun J hJ => ?_, inv_buildF f _ hlen₁ hne₁,
      inv_buildF f _ hlen₂ hne₂⟩
    · simpa using (List.mem_filter.mp hJ).2
    · have := (elems_buildF f _ hlen₁ hne₁ J).mp hJ
      simpa using (List.mem_filter.mp this).2
    · have := (elems_buildF f _ hlen₂ hne₂ J).mp hJ
      simpa using (List.mem_filter.mp this).2

theorem inv_build (Is : List IPoint) (hne : ∀ I ∈ Is, I.x ≤ I.y) : (build Is).Inv :=
  inv_buildF _ _ le_rfl hne

theorem elems_build (Is : List IPoint) (hne : ∀ I ∈ Is, I.x ≤ I.y) (J : IPoint) :
    J ∈ (build Is).elems ↔ J ∈ Is :=
  elems_buildF _ _ le_rfl hne J

/-- **Stabbing queries on a built tree** report exactly the input intervals containing `x`. -/
theorem mem_query_build (Is : List IPoint) (hne : ∀ I ∈ Is, I.x ≤ I.y) (x : ℤ) (J : IPoint) :
    J ∈ (build Is).query x ↔ J ∈ Is ∧ InIv x J := by
  rw [mem_query_iff _ (inv_build Is hne), elems_build Is hne]

end IvTree

end ComputationalGeometry
