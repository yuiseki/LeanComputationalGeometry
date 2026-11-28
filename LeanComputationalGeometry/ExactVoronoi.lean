import LeanComputationalGeometry.ExactCircle
import LeanComputationalGeometry.ExactHull
import LeanComputationalGeometry.Voronoi

/-!
# Exact nearest neighbours, closest pairs and Delaunay certificates

On integer coordinates, with distances compared through `sqDistI` (no square roots):

* `argminI f xs`: the first element of `xs` minimising `f` (`argminI_spec`);
* `nearestI q S`: a nearest site of `q` (`nearestI_sound`): it is an `IsNearest` site, so `q` is in
  its Voronoi cell; `none` only for no sites (`nearestI_eq_none_iff`);
* `closestPairI S`: a pair of entries at two different positions of `S` at least as close as
  every such pair (`closestPairI_sound`); duplicates give distance `0`;
* `checkDelaunayI S ts`: every index triple of `ts` names three sites turning counterclockwise
  whose circles contain no site strictly inside (`checkDelaunayI_sound`), and then the
  circumcenter of each is where the three Voronoi cells meet (`checkDelaunayI_voronoi`).

The algorithms are the brute-force ones: `O(n)` for a nearest neighbour, `O(n²)` pairs for the
closest pair, `O(|ts| · n)` InCircle tests for the Delaunay check. That the triangles of a passing
certificate also tile the convex hull of `S` is not checked here.
-/

namespace ComputationalGeometry

/-! ## Minimising over a list -/

/-- The first element of the list with the least value of `f`. -/
def argminI {α : Type*} (f : α → Int) : List α → Option α
  | [] => none
  | a :: rest =>
    match argminI f rest with
    | none => some a
    | some r => if f a ≤ f r then some a else some r

theorem argminI_eq_none_iff {α : Type*} (f : α → Int) (xs : List α) :
    argminI f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [argminI]
  | cons a rest =>
    simp only [argminI, reduceCtorEq, iff_false]
    cases argminI f rest with
    | none => simp
    | some r => dsimp only; split_ifs <;> simp

theorem argminI_spec {α : Type*} (f : α → Int) :
    ∀ (xs : List α) {r : α}, argminI f xs = some r → r ∈ xs ∧ ∀ y ∈ xs, f r ≤ f y := by
  intro xs
  induction xs with
  | nil => intro r h; simp [argminI] at h
  | cons a rest ih =>
    intro r h
    simp only [argminI] at h
    cases hm : argminI f rest with
    | none =>
      rw [hm] at h
      cases h
      have : rest = [] := (argminI_eq_none_iff f rest).mp hm
      subst this
      simp
    | some r' =>
      rw [hm] at h
      obtain ⟨hr', hmin⟩ := ih hm
      dsimp only at h
      split_ifs at h with hle
      · cases h
        refine ⟨List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact hle.trans (hmin y hy)
      · cases h
        refine ⟨List.mem_cons_of_mem _ hr', fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (not_le.mp hle).le
        · exact hmin y hy

/-! ## Nearest neighbours -/

/-- A nearest site of `q`. -/
def nearestI (q : IPoint) (S : List IPoint) : Option IPoint := argminI (sqDistI q) S

theorem nearestI_eq_none_iff (q : IPoint) (S : List IPoint) : nearestI q S = none ↔ S = [] :=
  argminI_eq_none_iff _ S

/-- **Nearest neighbour.** `nearestI` returns a nearest site, so `q` lies in its Voronoi cell. -/
theorem nearestI_sound {q r : IPoint} {S : List IPoint} (h : nearestI q S = some r) :
    r ∈ S ∧ IsNearest (ptSet S) q.toPoint2D r.toPoint2D ∧
      q.toPoint2D ∈ voronoiCell (ptSet S) r.toPoint2D := by
  obtain ⟨hr, hmin⟩ := argminI_spec _ S h
  have hN : IsNearest (ptSet S) q.toPoint2D r.toPoint2D := by
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (dist_le_dist_iff_sqDistI _ _ _ _).mpr (hmin t ht)
  exact ⟨hr, hN, hN.2⟩

/-! ## Closest pair -/

/-- All pairs of entries at two positions `i < j`, in order. -/
def allPairs : List IPoint → List (IPoint × IPoint)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ allPairs rest

/-- The pairs of `allPairs` are exactly the two-element sublists. -/
theorem mem_allPairs_iff {c d : IPoint} :
    ∀ S : List IPoint, (c, d) ∈ allPairs S ↔ List.Sublist [c, d] S := by
  intro S
  induction S with
  | nil => simp [allPairs]
  | cons a rest ih =>
    simp only [allPairs, List.mem_append, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨x, hx, rfl, rfl⟩ | h)
      · exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hx)
      · exact h.cons _
    · intro h
      rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
      · exact Or.inr h
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact Or.inl ⟨d, List.singleton_sublist.mp h, rfl, rfl⟩

/-- A closest pair of entries at two different positions. -/
def closestPairI (S : List IPoint) : Option (IPoint × IPoint) :=
  argminI (fun pq => sqDistI pq.1 pq.2) (allPairs S)

/-- **Closest pair.** The returned entries sit at two positions of `S`, and no other two entries
are closer. -/
theorem closestPairI_sound {S : List IPoint} {a b : IPoint} (h : closestPairI S = some (a, b)) :
    List.Sublist [a, b] S ∧ ∀ c d, List.Sublist [c, d] S →
      dist a.toPoint2D b.toPoint2D ≤ dist c.toPoint2D d.toPoint2D := by
  obtain ⟨hab, hmin⟩ := argminI_spec _ _ h
  refine ⟨(mem_allPairs_iff S).mp hab, fun c d hcd => ?_⟩
  exact (dist_le_dist_iff_sqDistI _ _ _ _).mpr (hmin (c, d) ((mem_allPairs_iff S).mpr hcd))

theorem closestPairI_eq_none_iff (S : List IPoint) : closestPairI S = none ↔ S.length < 2 := by
  rw [closestPairI, argminI_eq_none_iff]
  match S with
  | [] => simp [allPairs]
  | [a] => simp [allPairs]
  | a :: b :: rest => simp [allPairs]

/-! ## Delaunay certificates -/

/-- No site of `S` lies strictly inside the circle through `a`, `b`, `c`. -/
def emptyCircleI (S : List IPoint) (a b c : IPoint) : Bool :=
  S.all fun q => decide (inCircleI a b c q ≤ 0)

/-- **A local check only.** Every listed triangle names three sites turning counterclockwise
with an empty circumcircle. It does not check that the triangles tile the convex hull, that they
do not overlap, or that every site is used: the empty list passes for every `S`
(`checkDelaunayI_nil`), and so does any sublist of a passing list (`checkDelaunayI_sublist`). -/
def checkDelaunayI (S : List IPoint) (ts : List (Nat × Nat × Nat)) : Bool :=
  ts.all fun t =>
    match S[t.1]?, S[t.2.1]?, S[t.2.2]? with
    | some a, some b, some c => decide (0 < orientI a b c) && emptyCircleI S a b c
    | _, _, _ => false

/-- The local check accepts the empty list: it certifies no tiling. -/
theorem checkDelaunayI_nil (S : List IPoint) : checkDelaunayI S [] = true := rfl

/-- Dropping triangles keeps the local check passing: it certifies no covering. -/
theorem checkDelaunayI_sublist {S : List IPoint} {ts ts' : List (Nat × Nat × Nat)}
    (hsub : List.Sublist ts' ts) (h : checkDelaunayI S ts = true) : checkDelaunayI S ts' = true := by
  simp only [checkDelaunayI, List.all_eq_true] at h ⊢
  exact fun t ht => h t (hsub.subset ht)

theorem emptyCircleI_iff {S : List IPoint} {a b c : IPoint} (h : 0 < orientI a b c) :
    emptyCircleI S a b c = true ↔ EmptyCircle (ptSet S) a.toPoint2D b.toPoint2D c.toPoint2D := by
  have h' : 0 < orient a.toPoint2D b.toPoint2D c.toPoint2D := by
    rw [orient_toPoint2D]; exact_mod_cast h
  rw [emptyCircle_iff_inCircle_nonpos h']
  simp only [emptyCircleI, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro hq _ ⟨q, hq', rfl⟩
    rw [inCircle_toPoint2D]; exact_mod_cast hq q hq'
  · intro hq q hq'
    have := hq _ ⟨q, hq', rfl⟩
    rw [inCircle_toPoint2D] at this; exact_mod_cast this

/-- **Soundness of the Delaunay certificate.** Every certified triangle is a counterclockwise
triangle of sites with the empty-circle property. -/
theorem checkDelaunayI_sound {S : List IPoint} {ts : List (Nat × Nat × Nat)}
    (h : checkDelaunayI S ts = true) (t : Nat × Nat × Nat) (ht : t ∈ ts) :
    ∃ a b c, S[t.1]? = some a ∧ S[t.2.1]? = some b ∧ S[t.2.2]? = some c ∧ 0 < orientI a b c ∧
      EmptyCircle (ptSet S) a.toPoint2D b.toPoint2D c.toPoint2D := by
  have h1 := List.all_eq_true.mp h t ht
  revert h1
  cases ha : S[t.1]? <;> cases hb : S[t.2.1]? <;> cases hc : S[t.2.2]? <;> simp only [] <;>
    try (intro h; exact absurd h Bool.false_ne_true)
  rename_i a b c
  intro h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨a, b, c, rfl, rfl, rfl, h1.1, (emptyCircleI_iff h1.1).mp h1.2⟩

/-- **Duality for certified triangles.** The circumcenter of every certified triangle lies in the
Voronoi cells of its three vertices. -/
theorem checkDelaunayI_voronoi {S : List IPoint} {ts : List (Nat × Nat × Nat)}
    (h : checkDelaunayI S ts = true) (t : Nat × Nat × Nat) (ht : t ∈ ts) :
    ∃ a b c, S[t.1]? = some a ∧ S[t.2.1]? = some b ∧ S[t.2.2]? = some c ∧
      circumcenter a.toPoint2D b.toPoint2D c.toPoint2D ∈ voronoiCell (ptSet S) a.toPoint2D ∧
      circumcenter a.toPoint2D b.toPoint2D c.toPoint2D ∈ voronoiCell (ptSet S) b.toPoint2D ∧
      circumcenter a.toPoint2D b.toPoint2D c.toPoint2D ∈ voronoiCell (ptSet S) c.toPoint2D := by
  obtain ⟨a, b, c, ha, hb, hc, ho, hE⟩ := checkDelaunayI_sound h t ht
  have ho' : orient a.toPoint2D b.toPoint2D c.toPoint2D ≠ 0 := by
    rw [orient_toPoint2D]; exact_mod_cast ho.ne'
  exact ⟨a, b, c, ha, hb, hc, circumcenter_mem_voronoiCell ho' hE⟩

end ComputationalGeometry
