import LeanComputationalGeometry.Exact
import LeanComputationalGeometry.Triangle
import LeanComputationalGeometry.Polygon.Certificate

/-!
# Exact integer geometry for triangles and polygons

Computable `Int`-coordinate operations on triangles and polygons, proved equivalent to the
real-valued predicates and sums on `Point2D`:

* `ITriangle`: `isCCW`, `containsTest`, `strictContainsTest` (`mem_toSet_iff`, `mem_interior_toSet_iff`);
* Polygons (`List IPoint`): `signedArea2I`, `windingNumberI`, `onBoundaryI`, `inRegionI`;
* Triangulation certificate checker: `checkTriangulationI`, proved sound against
  `RawPolygon.IsTriangulation`.
-/

namespace ComputationalGeometry

/-! ## Triangles -/

/-- A triangle with integer vertices. -/
structure ITriangle where
  a : IPoint
  b : IPoint
  c : IPoint
  deriving DecidableEq, Repr

namespace ITriangle

/-- The real triangle with these vertices. -/
noncomputable def toTriangle (T : ITriangle) : Triangle :=
  ⟨T.a.toPoint2D, T.b.toPoint2D, T.c.toPoint2D⟩

/-- Whether `T` turns counterclockwise. -/
def isCCW (T : ITriangle) : Bool := decide (0 < orientI T.a T.b T.c)

/-- Closed triangle containment test (for counterclockwise `T`). -/
def containsTest (T : ITriangle) (p : IPoint) : Bool :=
  decide (0 ≤ orientI T.a T.b p ∧ 0 ≤ orientI T.b T.c p ∧ 0 ≤ orientI T.c T.a p)

/-- Strict interior triangle containment test (for counterclockwise `T`). -/
def strictContainsTest (T : ITriangle) (p : IPoint) : Bool :=
  decide (0 < orientI T.a T.b p ∧ 0 < orientI T.b T.c p ∧ 0 < orientI T.c T.a p)

theorem isCCW_iff (T : ITriangle) : T.toTriangle.IsCCW ↔ T.isCCW = true := by
  simp only [Triangle.IsCCW, Triangle.signedArea2, isCCW, toTriangle, orient_toPoint2D,
    decide_eq_true_eq]
  norm_cast

theorem containsTest_iff (T : ITriangle) (p : IPoint) :
    T.toTriangle.ContainsTest p.toPoint2D ↔ T.containsTest p = true := by
  simp only [Triangle.ContainsTest, containsTest, toTriangle, orient_toPoint2D, decide_eq_true_eq]
  norm_cast

theorem strictContainsTest_iff (T : ITriangle) (p : IPoint) :
    T.toTriangle.StrictContainsTest p.toPoint2D ↔ T.strictContainsTest p = true := by
  simp only [Triangle.StrictContainsTest, strictContainsTest, toTriangle, orient_toPoint2D,
    decide_eq_true_eq]
  norm_cast

theorem mem_toSet_iff (T : ITriangle) (h : T.isCCW = true) (p : IPoint) :
    p.toPoint2D ∈ T.toTriangle.toSet ↔ T.containsTest p = true := by
  rw [Triangle.mem_toSet_iff_containsTest ((isCCW_iff T).mpr h), containsTest_iff]

theorem mem_interior_toSet_iff (T : ITriangle) (h : T.isCCW = true) (p : IPoint) :
    p.toPoint2D ∈ interior T.toTriangle.toSet ↔ T.strictContainsTest p = true := by
  rw [Triangle.mem_interior_toSet_iff ((isCCW_iff T).mpr h), strictContainsTest_iff]

end ITriangle

/-! ## Polygon ring conversion and edge sums -/

/-- The `RawPolygon` corresponding to a list of integer points. -/
noncomputable def toRawPolygon (ps : List IPoint) : RawPolygon :=
  RawPolygon.ofList (ps.map IPoint.toPoint2D)

/-- Helper for summing a function `f` over cyclic edges of a list. -/
def sumEdgesAux {α : Type*} (f : α → α → Int) (first : α) : List α → Int
  | [] => 0
  | [last] => f last first
  | a :: b :: rest => f a b + sumEdgesAux f first (b :: rest)

def sumEdges {α : Type*} (f : α → α → Int) : List α → Int
  | [] => 0
  | p :: rest => sumEdgesAux f p (p :: rest)

def anyEdgesAux {α : Type*} (f : α → α → Bool) (first : α) : List α → Bool
  | [] => false
  | [last] => f last first
  | a :: b :: rest => f a b || anyEdgesAux f first (b :: rest)

def anyEdges {α : Type*} (f : α → α → Bool) : List α → Bool
  | [] => false
  | p :: rest => anyEdgesAux f p (p :: rest)

theorem finRotate_val_eq {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | m
  · exact Fin.elim0 i
  · simp only [finRotate, finAddFlip, Equiv.trans_apply, finCongr, Equiv.coe_fn_mk, Fin.val_cast]
    rcases h : finSumFinEquiv.symm i with j | j
    · have hi : i = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hi
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Nat.mod_eq_of_lt (Nat.add_lt_add_right j.isLt 1), Nat.add_comm]
    · have hi : i = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hi
      simp [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]

private theorem sumEdgesAux_eq {α : Type*} (f : α → α → Int) (first : α) (xs : List α)
    (hne : xs ≠ []) :
    sumEdgesAux f first xs =
      (∑ i : Fin (xs.length - 1),
        f (xs[i.val]'(by omega)) (xs[i.val + 1]'(by omega))) +
      f (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)) first := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [sumEdgesAux]
    | cons b tail =>
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne'
      simp only [sumEdgesAux, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      rw [ih']
      conv_rhs => erw [Fin.sum_univ_succ]
      simp [add_assoc]

theorem sumEdges_eq_fin_sum {α : Type*} (f : α → α → Int) (xs : List α) :
    sumEdges f xs =
      ∑ i : Fin xs.length, f (xs[i.val]) (xs[(finRotate xs.length i).val]) := by
  cases xs with
  | nil => simp [sumEdges]
  | cons a rest =>
    rw [sumEdges, sumEdgesAux_eq f a (a :: rest) (List.cons_ne_nil _ _)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · simp

theorem anyEdgesAux_eq {α : Type*} (f : α → α → Bool) (first : α) (xs : List α)
    (hne : xs ≠ []) :
    anyEdgesAux f first xs = true ↔
      (∃ i : Fin (xs.length - 1),
        f (xs[i.val]'(by omega)) (xs[i.val + 1]'(by omega)) = true) ∨
      f (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)) first = true := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [anyEdgesAux]
    | cons b tail =>
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne'
      simp only [anyEdgesAux, Bool.or_eq_true, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      rw [ih']
      constructor
      · rintro (h | ⟨i, h⟩ | h)
        · exact Or.inl ⟨⟨0, by omega⟩, h⟩
        · exact Or.inl ⟨i.succ, h⟩
        · exact Or.inr h
      · rintro (⟨i, h⟩ | h)
        · revert h
          refine Fin.cases ?_ ?_ i
          · intro h0
            exact Or.inl h0
          · intro j hj
            exact Or.inr (Or.inl ⟨j, hj⟩)
        · exact Or.inr (Or.inr h)

theorem anyEdges_eq_exists {α : Type*} (f : α → α → Bool) (xs : List α) :
    anyEdges f xs = true ↔
      ∃ i : Fin xs.length, f (xs[i.val]) (xs[(finRotate xs.length i).val]) = true := by
  cases xs with
  | nil => simp [anyEdges]
  | cons a rest =>
    rw [anyEdges, anyEdgesAux_eq f a (a :: rest) (List.cons_ne_nil _ _)]
    constructor
    · rintro (⟨i, h⟩ | h)
      · refine ⟨i.castSucc, ?_⟩
        have hrot : (finRotate (rest.length + 1) i.castSucc).val = i.val + 1 := by
          rw [finRotate_val_eq]
          exact Nat.mod_eq_of_lt (Nat.add_lt_add_right i.isLt 1)
        simpa [hrot] using h
      · refine ⟨Fin.last rest.length, ?_⟩
        have hrot : (finRotate (rest.length + 1) (Fin.last rest.length)).val = 0 := by
          rw [finRotate_val_eq]
          simp
        simpa [hrot] using h
    · rintro ⟨i, h⟩
      revert h
      refine Fin.lastCases ?_ ?_ i
      · intro hlast
        have hrot : (finRotate (rest.length + 1) (Fin.last rest.length)).val = 0 := by
          rw [finRotate_val_eq]
          simp
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact Or.inr (by simpa [hrot] using hlast)
      · intro j h
        have hrot : (finRotate (rest.length + 1) j.castSucc).val = j.val + 1 := by
          rw [finRotate_val_eq]
          exact Nat.mod_eq_of_lt (Nat.add_lt_add_right j.isLt 1)
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact Or.inl ⟨j, by simpa [hrot] using h⟩

/-! ## Signed area, winding number, and boundary -/

/-- Twice the signed area of `u × v` in `Int`. -/
def crossI (u v : IPoint) : Int := u.x * v.y - u.y * v.x

theorem cross_toPoint2D (u v : IPoint) :
    cross u.toPoint2D v.toPoint2D = (crossI u v : ℝ) := by
  simp only [cross, crossI, IPoint.x_toPoint2D, IPoint.y_toPoint2D]
  push_cast
  ring

private theorem sum_fin_edge_eq {β : Type*} [AddCommMonoid β] (ps : List IPoint)
    (f : IPoint → IPoint → β) :
    (∑ i : Fin (ps.map IPoint.toPoint2D).length,
      f ps[i.val] ps[(finRotate (ps.map IPoint.toPoint2D).length i).val]) =
    (∑ i : Fin ps.length, f ps[i.val] ps[(finRotate ps.length i).val]) := by
  refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa only [List.length_map] using i.isLt⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ hab
    exact Fin.ext (congrArg (@Fin.val ps.length) hab)
  · intro b _
    refine ⟨⟨b.val, by simp only [List.length_map]; exact b.isLt⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    have h1 : (finRotate (ps.map IPoint.toPoint2D).length i).val =
        (finRotate ps.length ⟨i.val, by simpa only [List.length_map] using i.isLt⟩).val := by
      simp only [finRotate_val_eq, List.length_map]
    simp only [h1]

/-- Twice the signed area of an integer polygon: the shoelace sum. -/
def signedArea2I (ps : List IPoint) : Int := sumEdges crossI ps

theorem signedArea2_toRawPolygon (ps : List IPoint) :
    (toRawPolygon ps).signedArea2 = (signedArea2I ps : ℝ) := by
  rw [signedArea2I, sumEdges_eq_fin_sum]
  unfold RawPolygon.signedArea2 toRawPolygon RawPolygon.ofList RawPolygon.next
  dsimp only
  simp only [List.get_eq_getElem, List.getElem_map, cross_toPoint2D]
  push_cast
  exact sum_fin_edge_eq ps (fun a b => (crossI a b : ℝ))

/-- Edge contribution to the winding number of `p` in `Int`. -/
def edgeContributionI (p a b : IPoint) : Int :=
  if a.y ≤ p.y ∧ p.y < b.y ∧ 0 < orientI a b p then 1
  else if b.y ≤ p.y ∧ p.y < a.y ∧ orientI a b p < 0 then -1
  else 0

theorem edgeContribution_toPoint2D (p a b : IPoint) :
    edgeContribution p.toPoint2D a.toPoint2D b.toPoint2D = edgeContributionI p a b := by
  unfold edgeContribution edgeContributionI
  simp only [IPoint.y_toPoint2D, orient_toPoint2D]
  norm_cast

/-- The winding number of `p` around an integer polygon. -/
def windingNumberI (ps : List IPoint) (p : IPoint) : Int :=
  sumEdges (edgeContributionI p) ps

theorem windingNumber_toRawPolygon (ps : List IPoint) (p : IPoint) :
    (toRawPolygon ps).windingNumber p.toPoint2D = windingNumberI ps p := by
  rw [windingNumberI, sumEdges_eq_fin_sum]
  unfold RawPolygon.windingNumber toRawPolygon RawPolygon.ofList RawPolygon.next
  dsimp only
  simp only [List.get_eq_getElem, List.getElem_map, edgeContribution_toPoint2D]
  exact sum_fin_edge_eq ps (edgeContributionI p)

/-- Whether `p` lies on the boundary of an integer polygon. -/
def onBoundaryI (ps : List IPoint) (p : IPoint) : Bool :=
  anyEdges (fun a b => onSegI ⟨a, b⟩ p) ps

theorem onBoundary_toRawPolygon (ps : List IPoint) (p : IPoint) :
    (toRawPolygon ps).OnBoundary p.toPoint2D ↔ onBoundaryI ps p = true := by
  rw [onBoundaryI, anyEdges_eq_exists]
  dsimp only [RawPolygon.OnBoundary, RawPolygon.edge, toRawPolygon, RawPolygon.ofList,
    RawPolygon.next]
  simp only [List.get_eq_getElem, List.getElem_map]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, by simpa only [List.length_map] using i.isLt⟩, ?_⟩
    have h1 : (finRotate (ps.map IPoint.toPoint2D).length i).val =
        (finRotate ps.length ⟨i.val, by simpa only [List.length_map] using i.isLt⟩).val := by
      simp only [finRotate_val_eq, List.length_map]
    simp only [h1] at hi
    exact (onSegI_iff ⟨ps[i.val], ps[(finRotate ps.length ⟨i.val, by simpa only [List.length_map] using i.isLt⟩).val]⟩ p).mp hi
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, by simp only [List.length_map]; exact i.isLt⟩, ?_⟩
    have h1 : (finRotate (ps.map IPoint.toPoint2D).length ⟨i.val, by simp only [List.length_map]; exact i.isLt⟩).val =
        (finRotate ps.length i).val := by
      simp only [finRotate_val_eq, List.length_map]
    simp only [h1]
    exact (onSegI_iff ⟨ps[i.val], ps[(finRotate ps.length i).val]⟩ p).mpr hi

/-- Whether `p` lies in the closed region bounded by an integer polygon (nonzero winding rule). -/
def inRegionI (ps : List IPoint) (p : IPoint) : Bool :=
  onBoundaryI ps p || windingNumberI ps p != 0

theorem region_toRawPolygon (ps : List IPoint) (p : IPoint) :
    p.toPoint2D ∈ (toRawPolygon ps).region ↔ inRegionI ps p = true := by
  simp only [RawPolygon.region, Set.mem_ofPred_eq, inRegionI, Bool.or_eq_true, bne_iff_ne,
    ne_eq, onBoundary_toRawPolygon, windingNumber_toRawPolygon]

/-! ## Triangulation certificate checker -/

/-- Count directed sides `(u, v)` in an index triangle list. -/
def sideCountI (ts : List (Nat × Nat × Nat)) (u v : Nat) : Nat :=
  ts.foldl (fun acc t =>
    acc + (if t.1 == u && t.2.1 == v then 1 else 0)
        + (if t.2.1 == u && t.2.2 == v then 1 else 0)
        + (if t.2.2 == u && t.1 == v then 1 else 0)) 0

/-- Whether a polygon of `n` vertices has a directed edge from `u` to `v`. -/
def edgeCountI (n u v : Nat) : Nat :=
  if n == 0 then 0
  else if (u + 1) % n == v then 1 else 0

/-- Check side balance for a fixed `u` and all `v < k`. -/
def checkSidesAux (n : Nat) (ts : List (Nat × Nat × Nat)) (u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    (sideCountI ts u v + edgeCountI n v u == sideCountI ts v u + edgeCountI n u v) &&
    checkSidesAux n ts u v

/-- Check side balance for all `u < k` and `v < n`. -/
def checkSidesAll (n : Nat) (ts : List (Nat × Nat × Nat)) : Nat → Bool
  | 0 => true
  | u + 1 => checkSidesAux n ts u n && checkSidesAll n ts u

/-- Check that a single index triangle has valid indices and is counterclockwise. -/
def checkTriCCW (ps : List IPoint) (t : Nat × Nat × Nat) : Bool :=
  match ps[t.1]?, ps[t.2.1]?, ps[t.2.2]? with
  | some a, some b, some c => decide (0 < orientI a b c)
  | _, _, _ => false

/-- Check an external triangulation certificate `ts` for an integer polygon `ps`. -/
def checkTriangulationI (ps : List IPoint) (ts : List (Nat × Nat × Nat)) : Bool :=
  (ts.all fun t => checkTriCCW ps t) && checkSidesAll ps.length ts ps.length

private theorem sideCountI_foldl (ts : List (Nat × Nat × Nat)) (u v init : Nat) :
    ts.foldl (fun acc t =>
      acc + (if t.1 == u && t.2.1 == v then 1 else 0)
          + (if t.2.1 == u && t.2.2 == v then 1 else 0)
          + (if t.2.2 == u && t.1 == v then 1 else 0)) init =
    init + sideCountI ts u v := by
  induction ts generalizing init with
  | nil => simp [sideCountI]
  | cons t ts ih =>
    simp only [sideCountI, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih, ih (init := (if t.1 == u && t.2.1 == v then 1 else 0) +
      (if t.2.1 == u && t.2.2 == v then 1 else 0) +
      (if t.2.2 == u && t.1 == v then 1 else 0))]
    omega

private theorem sideCountI_eq_sideCount (P : RawPolygon)
    (ts : List (Fin P.n × Fin P.n × Fin P.n)) (u v : Fin P.n) :
    sideCountI (ts.map fun t => (t.1.val, t.2.1.val, t.2.2.val)) u.val v.val =
      P.sideCount ts u v := by
  induction ts with
  | nil => simp [sideCountI, RawPolygon.sideCount]
  | cons t ts ih =>
    simp only [List.map_cons, sideCountI, List.foldl_cons, Nat.zero_add]
    rw [sideCountI_foldl]
    simp only [sideCountI] at ih ⊢
    rw [ih]
    unfold RawPolygon.sideCount
    simp only [List.map_cons, List.sum_cons]
    have h1 : (t.1.val == u.val && t.2.1.val == v.val) = decide ((t.1, t.2.1) = (u, v)) := by
      rw [Bool.eq_iff_iff]; simp [Fin.ext_iff, Prod.ext_iff]
    have h2 : (t.2.1.val == u.val && t.2.2.val == v.val) = decide ((t.2.1, t.2.2) = (u, v)) := by
      rw [Bool.eq_iff_iff]; simp [Fin.ext_iff, Prod.ext_iff]
    have h3 : (t.2.2.val == u.val && t.1.val == v.val) = decide ((t.2.2, t.1) = (u, v)) := by
      rw [Bool.eq_iff_iff]; simp [Fin.ext_iff, Prod.ext_iff]
    simp only [h1, h2, h3, decide_eq_true_eq]

private theorem edgeCountI_eq_edgeCount (P : RawPolygon) (u v : Fin P.n) :
    edgeCountI P.n u.val v.val = P.edgeCount u v := by
  have hn : P.n ≠ 0 := Nat.ne_of_gt (Fin.pos u)
  unfold edgeCountI RawPolygon.edgeCount RawPolygon.next
  simp only [beq_iff_eq, hn, ↓reduceIte]
  rw [← finRotate_val_eq u]
  by_cases h : (finRotate P.n u).val = v.val
  · have h' : finRotate P.n u = v := Fin.ext h
    simp only [h', ↓reduceIte]
  · have h' : finRotate P.n u ≠ v := fun heq => h (congrArg Fin.val heq)
    simp only [h, h', ↓reduceIte]

private theorem checkSidesAux_spec {n : Nat} {ts : List (Nat × Nat × Nat)} {u k : Nat}
    (h : checkSidesAux n ts u k = true) {v : Nat} (hv : v < k) :
    sideCountI ts u v + edgeCountI n v u = sideCountI ts v u + edgeCountI n u v := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkSidesAux, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkSidesAll_spec {n : Nat} {ts : List (Nat × Nat × Nat)} {k : Nat}
    (h : checkSidesAll n ts k = true) {u v : Nat} (hu : u < k) (hv : v < n) :
    sideCountI ts u v + edgeCountI n v u = sideCountI ts v u + edgeCountI n u v := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkSidesAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · exact ih h.2 hlt
    · exact checkSidesAux_spec h.1 hv

theorem checkTriangulationI_sound {ps : List IPoint} {ts : List (Nat × Nat × Nat)}
    (h : checkTriangulationI ps ts = true) :
    ∃ tsFin : List (Fin (toRawPolygon ps).n × Fin (toRawPolygon ps).n × Fin (toRawPolygon ps).n),
      (tsFin.map fun t => (t.1.val, t.2.1.val, t.2.2.val)) = ts ∧
      (toRawPolygon ps).IsTriangulation tsFin := by
  simp only [checkTriangulationI, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hccw, hsides⟩ := h
  have hbuild : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, checkTriCCW ps t = true) →
      ∃ lFin : List (Fin (toRawPolygon ps).n × Fin (toRawPolygon ps).n × Fin (toRawPolygon ps).n),
        (lFin.map fun t => (t.1.val, t.2.1.val, t.2.2.val)) = l ∧
        ∀ t ∈ lFin, ((toRawPolygon ps).idxTriangle t).IsCCW := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, fun _ hmem => by simp at hmem⟩
    | cons t rest ih =>
      have ht := hl t List.mem_cons_self
      obtain ⟨rFin, hrMap, hrCCW⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      unfold checkTriCCW at ht
      cases h1 : ps[t.1]? with
      | none => simp [h1] at ht
      | some a =>
        cases h2 : ps[t.2.1]? with
        | none => simp [h1, h2] at ht
        | some b =>
          cases h3 : ps[t.2.2]? with
          | none => simp [h1, h2, h3] at ht
          | some c =>
            simp only [h1, h2, h3, decide_eq_true_eq] at ht
            have ha : t.1 < (toRawPolygon ps).n := by
              simpa [toRawPolygon, RawPolygon.ofList] using (List.getElem?_eq_some_iff.mp h1).1
            have hb : t.2.1 < (toRawPolygon ps).n := by
              simpa [toRawPolygon, RawPolygon.ofList] using (List.getElem?_eq_some_iff.mp h2).1
            have hc : t.2.2 < (toRawPolygon ps).n := by
              simpa [toRawPolygon, RawPolygon.ofList] using (List.getElem?_eq_some_iff.mp h3).1
            have ha_eq : ps[t.1]'(by simpa [toRawPolygon, RawPolygon.ofList] using ha) = a :=
              (List.getElem?_eq_some_iff.mp h1).2
            have hb_eq : ps[t.2.1]'(by simpa [toRawPolygon, RawPolygon.ofList] using hb) = b :=
              (List.getElem?_eq_some_iff.mp h2).2
            have hc_eq : ps[t.2.2]'(by simpa [toRawPolygon, RawPolygon.ofList] using hc) = c :=
              (List.getElem?_eq_some_iff.mp h3).2
            refine ⟨(⟨t.1, ha⟩, ⟨t.2.1, hb⟩, ⟨t.2.2, hc⟩) :: rFin, by simp [hrMap], ?_⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · dsimp only [Triangle.IsCCW, Triangle.signedArea2, RawPolygon.idxTriangle, toRawPolygon,
                RawPolygon.ofList]
              simp only [List.get_eq_getElem, List.getElem_map]
              rw [ha_eq, hb_eq, hc_eq, orient_toPoint2D]
              exact Int.cast_pos.mpr ht
            · exact hrCCW x hx
  obtain ⟨tsFin, hmap, hFinCCW⟩ := hbuild ts hccw
  refine ⟨tsFin, hmap, ⟨hFinCCW, fun u v => ?_⟩⟩
  have hu : u.val < ps.length := by simpa [toRawPolygon, RawPolygon.ofList] using u.isLt
  have hv : v.val < ps.length := by simpa [toRawPolygon, RawPolygon.ofList] using v.isLt
  have hbal := checkSidesAll_spec hsides hu hv
  rw [← hmap] at hbal
  rw [sideCountI_eq_sideCount, sideCountI_eq_sideCount] at hbal
  have hn : ps.length = (toRawPolygon ps).n := by simp [toRawPolygon, RawPolygon.ofList]
  rw [hn] at hbal
  rw [edgeCountI_eq_edgeCount, edgeCountI_eq_edgeCount] at hbal
  exact hbal

end ComputationalGeometry
