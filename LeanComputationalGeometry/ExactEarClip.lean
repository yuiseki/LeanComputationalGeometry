import LeanComputationalGeometry.ExactPolygon
import LeanComputationalGeometry.Polygon.EarClip

/-!
# Computable simplicity test and ear clipping over `Int`

This module extends `Exact.lean` and `ExactPolygon.lean` with:
1. `isSimpleI`: decidable simplicity check for integer-coordinate polygons,
   proved exact against `RawPolygon.IsSimple` (`isSimpleI_iff`).
2. `earClipI`: executable ear-clipping triangulator returning index triples
   `Option (List (Nat × Nat × Nat))`, together with `earClipI_sound` proving
   that any returned triangulation passes `checkTriangulationI` (and hence is a
   valid `RawPolygon.IsTriangulation` by `checkTriangulationI_sound`), and
   `earClipI_region_and_disjoint` combining simplicity and ear clipping to
   describe the real polygon's region.
-/

namespace ComputationalGeometry

/-! ## Simplicity test -/

def checkRowAux (f : Nat → Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => f i j && checkRowAux f i j

def checkAllPairsAux (n : Nat) (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => checkRowAux f i n && checkAllPairsAux n f i

def checkAllPairs (n : Nat) (f : Nat → Nat → Bool) : Bool :=
  checkAllPairsAux n f n

/-- Decidable simplicity check for an integer-coordinate polygon.
Checks `3 ≤ ps.length`, nondegenerate edges, consecutive edges meeting only at
their shared vertex, and non-consecutive edges disjoint. -/
def isSimpleI (ps : List IPoint) : Bool :=
  let n := ps.length
  if n < 3 then false
  else
    let edgesNondeg := (List.range n).all fun i =>
      match ps[i]?, ps[(i + 1) % n]? with
      | some a, some b => a != b
      | _, _ => false
    let adjOk := (List.range n).all fun i =>
      match ps[i]?, ps[(i + 1) % n]?, ps[(i + 2) % n]? with
      | some a, some b, some c =>
        orientI a b c != 0 || (!onSegI ⟨a, b⟩ c && !onSegI ⟨b, c⟩ a)
      | _, _, _ => false
    let nonadjOk := checkAllPairs n fun i j =>
      if i < j && (i + 1) % n != j && (j + 1) % n != i then
        match ps[i]?, ps[(i + 1) % n]?, ps[j]?, ps[(j + 1) % n]? with
        | some a, some b, some c, some d => !intersectTestI ⟨a, b⟩ ⟨c, d⟩
        | _, _, _, _ => false
      else true
    edgesNondeg && adjOk && nonadjOk

/-! ## Executable ear clipping -/

def prevIdx (n k : Nat) : Nat :=
  if k == 0 then n - 1 else k - 1

def nextIdx (n k : Nat) : Nat :=
  if k + 1 == n then 0 else k + 1

/-- Check whether vertex `k` of `ring` is a valid CCW ear (convex and no other
vertex of `ring` lies in the closed ear triangle). -/
def isEarAtI (ring : List (Nat × IPoint)) (k : Nat) : Bool :=
  let n := ring.length
  if n < 3 || n ≤ k then false
  else
    let pi := prevIdx n k
    let ni := nextIdx n k
    match ring[pi]?, ring[k]?, ring[ni]? with
    | some prev, some curr, some next =>
      if 0 < orientI prev.2 curr.2 next.2 then
        let tri : ITriangle := ⟨prev.2, curr.2, next.2⟩
        (List.range n).all fun j =>
          if j == pi || j == k || j == ni then true
          else match ring[j]? with
            | some m => !tri.containsTest m.2
            | none => true
      else false
    | _, _, _ => false

def findEarAux (ring : List (Nat × IPoint)) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
    let k := ring.length - (m + 1)
    if isEarAtI ring k then some k else findEarAux ring m

/-- Find the first ear index in `ring`, if any. -/
def findEarI (ring : List (Nat × IPoint)) : Option Nat :=
  findEarAux ring ring.length

private theorem findEarAux_lt (ring : List (Nat × IPoint)) (m k : Nat)
    (hm : m ≤ ring.length) (h : findEarAux ring m = some k) :
    k < ring.length ∧ isEarAtI ring k = true := by
  induction m with
  | zero => simp [findEarAux] at h
  | succ m ih =>
    simp only [findEarAux] at h
    split_ifs at h with hear
    · cases h
      exact ⟨by omega, hear⟩
    · exact ih (by omega) h

private theorem findEarI_lt (ring : List (Nat × IPoint)) (k : Nat)
    (h : findEarI ring = some k) :
    k < ring.length ∧ isEarAtI ring k = true :=
  findEarAux_lt ring ring.length k (Nat.le_refl _) h

/-- Auxiliary ear-clipping loop on a ring of `(originalIndex, IPoint)` pairs,
bounded by `fuel` steps so kernel reduction (`decide`, `rfl`) unfolds cleanly
without `WellFounded.fix`. -/
def earClipAuxI : Nat → List (Nat × IPoint) → Option (List (Nat × Nat × Nat))
  | 0, _ => none
  | fuel + 1, ring =>
    if ring.length < 3 then none
    else if ring.length = 3 then
      match ring with
      | [p0, p1, p2] =>
        if 0 < orientI p0.2 p1.2 p2.2 then some [(p0.1, p1.1, p2.1)] else none
      | _ => none
    else
      match findEarI ring with
      | none => none
      | some k =>
        let n := ring.length
        let pi := prevIdx n k
        let ni := nextIdx n k
        match ring[pi]?, ring[k]?, ring[ni]? with
        | some prev, some curr, some next =>
          match earClipAuxI fuel (ring.eraseIdx k) with
          | none => none
          | some rest => some ((prev.1, curr.1, next.1) :: rest)
        | _, _, _ => none

def zipWithIndexAux : Nat → List IPoint → List (Nat × IPoint)
  | _, [] => []
  | i, p :: ps => (i, p) :: zipWithIndexAux (i + 1) ps

/-- Executable ear clipping for an integer-coordinate polygon.
Returns `some ts` of CCW index triples `(i, j, k)` when successful, or `none`
if the polygon has `< 3` vertices, is clockwise, or gets stuck without an ear. -/
def earClipI (ps : List IPoint) : Option (List (Nat × Nat × Nat)) :=
  earClipAuxI ps.length (zipWithIndexAux 0 ps)

/-! ## Soundness of `earClipI` -/

private theorem zipWithIndexAux_getElem? (base : Nat) (ps : List IPoint) (idx : Nat)
    (p : IPoint) :
    (idx, p) ∈ zipWithIndexAux base ps →
    base ≤ idx ∧ ps[idx - base]? = some p := by
  induction ps generalizing base with
  | nil => simp [zipWithIndexAux]
  | cons hd tl ih =>
    intro hmem
    simp only [zipWithIndexAux, List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · simp
    · obtain ⟨hle, hget⟩ := ih (base + 1) hmem
      refine ⟨by omega, ?_⟩
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

private theorem earClipAuxI_all_ccw (ps : List IPoint) :
    ∀ (fuel : Nat) (ring : List (Nat × IPoint)),
    (∀ x ∈ ring, ps[x.1]? = some x.2) →
    ∀ (ts : List (Nat × Nat × Nat)), earClipAuxI fuel ring = some ts →
    ts.all (fun t => checkTriCCW ps t) = true
  | 0, _, _, _, hts => by simp [earClipAuxI] at hts
  | fuel + 1, ring, hinv, ts, hts => by
    by_cases h3 : ring.length < 3
    · simp [earClipAuxI, h3] at hts
    · by_cases hEq3 : ring.length = 3
      · rcases ring with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
        · simp at hEq3
        · simp at hEq3
        · simp at hEq3
        · simp [earClipAuxI] at hts
          by_cases hor : 0 < orientI p0.2 p1.2 p2.2
          · simp [hor] at hts
            subst hts
            simp only [List.all_cons, List.all_nil, Bool.and_true, checkTriCCW]
            have h0 := hinv p0 (by simp)
            have h1 := hinv p1 (by simp)
            have h2 := hinv p2 (by simp)
            simp [h0, h1, h2, hor]
          · simp [hor] at hts
        · simp at hEq3
      · simp only [earClipAuxI, h3, hEq3, ↓reduceIte] at hts
        cases hFind : findEarI ring with
        | none => simp [hFind] at hts
        | some k =>
          simp only [hFind] at hts
          have ⟨hlt, hEar⟩ := findEarI_lt ring k hFind
          have hpi_lt : prevIdx ring.length k < ring.length := by
            simp only [prevIdx, beq_iff_eq]; split_ifs <;> omega
          have hni_lt : nextIdx ring.length k < ring.length := by
            simp only [nextIdx, beq_iff_eq]; split_ifs <;> omega
          simp only [List.getElem?_eq_getElem hpi_lt, List.getElem?_eq_getElem hlt,
            List.getElem?_eq_getElem hni_lt] at hts
          have hOr : 0 < orientI ring[prevIdx ring.length k].2 ring[k].2
              ring[nextIdx ring.length k].2 := by
            have hnotbad : (ring.length < 3 || ring.length ≤ k) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
            simp only [isEarAtI, hnotbad, Bool.false_eq_true, ↓reduceIte,
              List.getElem?_eq_getElem hpi_lt, List.getElem?_eq_getElem hlt,
              List.getElem?_eq_getElem hni_lt] at hEar
            by_cases hor : 0 < orientI ring[prevIdx ring.length k].2 ring[k].2
                ring[nextIdx ring.length k].2
            · exact hor
            · simp [hor] at hEar
          cases hrec : earClipAuxI fuel (ring.eraseIdx k) with
          | none => simp [hrec] at hts
          | some rest =>
            simp only [hrec, Option.some.injEq] at hts
            subst hts
            simp only [List.all_cons, Bool.and_eq_true]
            constructor
            · simp only [checkTriCCW]
              have h0 := hinv _ (List.getElem_mem hpi_lt)
              have h1 := hinv _ (List.getElem_mem hlt)
              have h2 := hinv _ (List.getElem_mem hni_lt)
              simp [h0, h1, h2, hOr]
            · exact earClipAuxI_all_ccw ps fuel (ring.eraseIdx k)
                (fun x hx => hinv x (List.mem_of_mem_eraseIdx hx)) rest hrec

private def linearPairs (first : Nat × IPoint) : List (Nat × IPoint) → List (Nat × Nat)
  | [] => []
  | [last] => [(last.1, first.1)]
  | a :: b :: rest => (a.1, b.1) :: linearPairs first (b :: rest)

private def cycPairs : List (Nat × IPoint) → List (Nat × Nat)
  | [] => []
  | a :: rest => linearPairs a (a :: rest)

private def dirBalance (a b u v : Nat) : Int :=
  (if a == u && b == v then 1 else 0) - (if a == v && b == u then 1 else 0)

private def edgesBalance (es : List (Nat × Nat)) (u v : Nat) : Int :=
  es.foldl (fun acc e => acc + dirBalance e.1 e.2 u v) 0

private def sidesBalance (ts : List (Nat × Nat × Nat)) (u v : Nat) : Int :=
  (sideCountI ts u v : Int) - (sideCountI ts v u : Int)

private theorem edgesBalance_foldl (es : List (Nat × Nat)) (u v : Nat) (init : Int) :
    es.foldl (fun acc e => acc + dirBalance e.1 e.2 u v) init =
    init + edgesBalance es u v := by
  induction es generalizing init with
  | nil => simp [edgesBalance]
  | cons e es ih =>
    simp only [edgesBalance, List.foldl_cons, Int.zero_add] at ih ⊢
    rw [ih, ih (init := dirBalance e.1 e.2 u v)]
    omega

private theorem edgesBalance_cons (e : Nat × Nat) (es : List (Nat × Nat)) (u v : Nat) :
    edgesBalance (e :: es) u v = dirBalance e.1 e.2 u v + edgesBalance es u v := by
  simp only [edgesBalance, List.foldl_cons, Int.zero_add]
  exact edgesBalance_foldl es u v _

private theorem sideCountI_cons (t : Nat × Nat × Nat) (ts : List (Nat × Nat × Nat)) (u v : Nat) :
    sideCountI (t :: ts) u v =
      (if t.1 == u && t.2.1 == v then 1 else 0) +
      (if t.2.1 == u && t.2.2 == v then 1 else 0) +
      (if t.2.2 == u && t.1 == v then 1 else 0) +
      sideCountI ts u v := by
  conv_lhs => simp only [sideCountI, List.foldl_cons, Nat.zero_add]
  have hfold : ∀ init,
      ts.foldl (fun acc s =>
        acc + (if s.1 == u && s.2.1 == v then 1 else 0)
            + (if s.2.1 == u && s.2.2 == v then 1 else 0)
            + (if s.2.2 == u && s.1 == v then 1 else 0)) init =
      init + sideCountI ts u v := by
    intro init
    induction ts generalizing init with
    | nil => simp [sideCountI]
    | cons s ss ih =>
      simp only [sideCountI, List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih, ih (init := (if s.1 == u && s.2.1 == v then 1 else 0)
            + (if s.2.1 == u && s.2.2 == v then 1 else 0)
            + (if s.2.2 == u && s.1 == v then 1 else 0))]
      omega
  rw [hfold]

private theorem sidesBalance_cons (t : Nat × Nat × Nat) (ts : List (Nat × Nat × Nat)) (u v : Nat) :
    sidesBalance (t :: ts) u v =
      dirBalance t.1 t.2.1 u v + dirBalance t.2.1 t.2.2 u v + dirBalance t.2.2 t.1 u v +
      sidesBalance ts u v := by
  simp only [sidesBalance, sideCountI_cons, dirBalance]
  push_cast
  omega

private theorem linearPairs_change_mid (first : Nat × IPoint)
    (l : List (Nat × IPoint)) (hl : l ≠ []) (curr : Nat × IPoint)
    (r : List (Nat × IPoint)) (hr : r ≠ []) (u v : Nat) :
    edgesBalance (linearPairs first (l ++ curr :: r)) u v -
    edgesBalance (linearPairs first (l ++ r)) u v =
      dirBalance (l.getLast hl).1 curr.1 u v +
      dirBalance curr.1 (r.head hr).1 u v -
      dirBalance (l.getLast hl).1 (r.head hr).1 u v := by
  induction l with
  | nil => contradiction
  | cons a l' ih =>
    cases l' with
    | nil =>
      cases r with
      | nil => contradiction
      | cons b r' =>
        simp [linearPairs, edgesBalance_cons]
        omega
    | cons b l'' =>
      have hl' : b :: l'' ≠ [] := List.cons_ne_nil _ _
      have ih_res := ih hl'
      simp only [List.cons_append, linearPairs, edgesBalance_cons] at ih_res ⊢
      have hlast : (a :: b :: l'').getLast hl = (b :: l'').getLast hl' := rfl
      rw [hlast]
      omega

private theorem linearPairs_change_last (first : Nat × IPoint)
    (l : List (Nat × IPoint)) (hl : l ≠ []) (curr : Nat × IPoint) (u v : Nat) :
    edgesBalance (linearPairs first (l ++ [curr])) u v -
    edgesBalance (linearPairs first l) u v =
      dirBalance (l.getLast hl).1 curr.1 u v +
      dirBalance curr.1 first.1 u v -
      dirBalance (l.getLast hl).1 first.1 u v := by
  induction l with
  | nil => contradiction
  | cons a l' ih =>
    cases l' with
    | nil =>
      simp [linearPairs, edgesBalance_cons]
      omega
    | cons b l'' =>
      have hl' : b :: l'' ≠ [] := List.cons_ne_nil _ _
      have ih_res := ih hl'
      simp only [List.cons_append, linearPairs, edgesBalance_cons] at ih_res ⊢
      have hlast : (a :: b :: l'').getLast hl = (b :: l'').getLast hl' := rfl
      rw [hlast]
      omega

private theorem linearPairs_change_first_aux (x x' : Nat × IPoint)
    (ys : List (Nat × IPoint)) (hys : ys ≠ []) (u v : Nat) :
    edgesBalance (linearPairs x ys) u v -
    edgesBalance (linearPairs x' ys) u v =
      dirBalance (ys.getLast hys).1 x.1 u v -
      dirBalance (ys.getLast hys).1 x'.1 u v := by
  induction ys with
  | nil => contradiction
  | cons y ys' ihy =>
    cases ys' with
    | nil => simp [linearPairs, edgesBalance_cons]
    | cons z ys'' =>
      have hys' : z :: ys'' ≠ [] := List.cons_ne_nil _ _
      have ih := ihy hys'
      simp only [linearPairs, edgesBalance_cons] at ih ⊢
      have hlast : (y :: z :: ys'').getLast hys = (z :: ys'').getLast hys' := rfl
      rw [hlast]
      omega

private theorem linearPairs_change_first (curr : Nat × IPoint)
    (r : List (Nat × IPoint)) (hr : r ≠ []) (u v : Nat) :
    edgesBalance (linearPairs curr (curr :: r)) u v -
    edgesBalance (linearPairs (r.head hr) r) u v =
      dirBalance (r.getLast hr).1 curr.1 u v +
      dirBalance curr.1 (r.head hr).1 u v -
      dirBalance (r.getLast hr).1 (r.head hr).1 u v := by
  cases r with
  | nil => contradiction
  | cons b r' =>
    have haux := linearPairs_change_first_aux curr b (b :: r') (List.cons_ne_nil _ _) u v
    simp only [linearPairs, edgesBalance_cons, List.head_cons] at haux ⊢
    omega

private theorem dirBalance_symm (a b u v : Nat) :
    dirBalance a b u v = - dirBalance b a u v := by
  simp only [dirBalance, Bool.and_comm]
  omega

private theorem cycPairs_eraseIdx (ring : List (Nat × IPoint)) (k : Nat)
    (hk : k < ring.length) (h4 : 4 ≤ ring.length) (u v : Nat) :
    let pi := prevIdx ring.length k
    let ni := nextIdx ring.length k
    have hpi : pi < ring.length := by dsimp only [pi, prevIdx]; simp only [beq_iff_eq]; split_ifs <;> omega
    have hni : ni < ring.length := by dsimp only [ni, nextIdx]; simp only [beq_iff_eq]; split_ifs <;> omega
    edgesBalance (cycPairs ring) u v - edgesBalance (cycPairs (ring.eraseIdx k)) u v =
      dirBalance ring[pi].1 ring[k].1 u v +
      dirBalance ring[k].1 ring[ni].1 u v -
      dirBalance ring[pi].1 ring[ni].1 u v := by
  intro pi ni hpi hni
  have hsplit : ring = ring.take k ++ ring[k] :: ring.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have herase : ring.eraseIdx k = ring.take k ++ ring.drop (k + 1) :=
    List.eraseIdx_eq_take_drop_succ ring k
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- k = 0
    rcases ring with _ | ⟨curr, r⟩
    · simp at h4
    · have hr : r ≠ [] := by intro h; subst h; simp at h4
      have hpi_eq : prevIdx (curr :: r).length 0 = r.length := by simp [prevIdx]
      have hni_eq : nextIdx (curr :: r).length 0 = 1 := by simp [nextIdx]; omega
      have hr0 : (curr :: r)[0] = curr := rfl
      have hpi_val : (curr :: r)[pi] = r.getLast hr := by
        have hpi_idx : (curr :: r)[pi] = (curr :: r)[r.length] := by
          simp only [pi, hpi_eq]
          rfl
        obtain ⟨m, hm⟩ : ∃ m, r.length = m + 1 :=
          ⟨r.length - 1, by have := List.length_pos_of_ne_nil hr; omega⟩
        rw [hpi_idx, List.getLast_eq_getElem]
        simp only [hm, List.getElem_cons_succ, Nat.add_sub_cancel]
      have hni_val : (curr :: r)[ni] = r.head hr := by
        simp only [ni, hni_eq, List.getElem_cons_succ]
        cases r with
        | nil => contradiction
        | cons b _ => rfl
      rw [hpi_val, hni_val, hr0]
      simp only [List.eraseIdx_zero, List.tail_cons, cycPairs]
      cases r with
      | nil => contradiction
      | cons b r' =>
        exact linearPairs_change_first curr (b :: r') hr u v
  · -- k > 0
    have hl : ring.take k ≠ [] := by
      intro h; have := congrArg List.length h; simp [Nat.min_eq_left (Nat.le_of_lt hk)] at this; omega
    cases hdrop : ring.drop (k + 1) with
    | nil =>
      -- k = ring.length - 1
      have hk_last : k = ring.length - 1 := by
        have := congrArg List.length hdrop
        simp only [List.length_drop, List.length_nil] at this
        omega
      have hpi_eq : pi = k - 1 := by
        have hne0 : (k == 0) = false := beq_false_of_ne (by omega)
        simp [pi, prevIdx, hne0]
      have hni_eq : ni = 0 := by
        have heqn : (k + 1 == ring.length) = true := beq_iff_eq.mpr (by omega)
        simp [ni, nextIdx, heqn]
      obtain ⟨hd, tl, htl⟩ : ∃ hd tl, ring.take k = hd :: tl := by
        cases h : ring.take k with
        | nil => contradiction
        | cons hd tl => exact ⟨hd, tl, rfl⟩
      have hring_eq : ring = (hd :: tl) ++ [ring[k]] := by
        rw [← htl]
        conv_lhs => rw [hsplit, hdrop]
      have herase_eq : ring.eraseIdx k = hd :: tl := by
        rw [herase, hdrop, List.append_nil, htl]
      have hlast_eq : (hd :: tl).getLast (List.cons_ne_nil _ _) = ring[pi] := by
        have : (ring.take k).getLast hl = ring[k - 1] := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          simp [Nat.min_eq_left (Nat.le_of_lt hk)]
        simpa [htl, pi, hpi_eq] using this
      have hhead_eq : hd = ring[ni] := by
        have h0 : (ring.take k)[0]'(by simp [Nat.min_eq_left (Nat.le_of_lt hk)]; omega) = ring[0] :=
          List.getElem_take
        simpa [htl, ni, hni_eq] using h0
      rw [← hlast_eq, ← hhead_eq]
      rw [herase_eq]
      conv_lhs => arg 1; rw [hring_eq]
      simp only [cycPairs, List.cons_append]
      exact linearPairs_change_last hd (hd :: tl) (List.cons_ne_nil _ _) ring[k] u v
    | cons d dr =>
      -- 0 < k < ring.length - 1
      have hk_lt : k + 1 < ring.length := by
        have := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at this
        omega
      have hpi_eq : pi = k - 1 := by
        have hne0 : (k == 0) = false := beq_false_of_ne (by omega)
        simp [pi, prevIdx, hne0]
      have hni_eq : ni = k + 1 := by
        have hnen : (k + 1 == ring.length) = false := beq_false_of_ne (by omega)
        simp [ni, nextIdx, hnen]
      obtain ⟨hd, tl, htl⟩ : ∃ hd tl, ring.take k = hd :: tl := by
        cases h : ring.take k with
        | nil => contradiction
        | cons hd tl => exact ⟨hd, tl, rfl⟩
      have hring_eq : ring = (hd :: tl) ++ ring[k] :: (d :: dr) := by
        rw [← htl]
        conv_lhs => rw [hsplit, hdrop]
      have herase_eq : ring.eraseIdx k = (hd :: tl) ++ (d :: dr) := by
        rw [herase, htl, hdrop]
      have hlast_eq : (hd :: tl).getLast (List.cons_ne_nil _ _) = ring[pi] := by
        have : (ring.take k).getLast hl = ring[k - 1] := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          simp [Nat.min_eq_left (Nat.le_of_lt hk)]
        simpa [htl, pi, hpi_eq] using this
      have hhead_eq : (d :: dr).head (List.cons_ne_nil _ _) = ring[ni] := by
        have : (ring.drop (k + 1))[0]'(by rw [hdrop]; simp) = ring[k + 1] := by
          simp [List.getElem_drop]
        simpa [hdrop, ni, hni_eq] using this
      rw [← hlast_eq, ← hhead_eq]
      rw [herase_eq]
      conv_lhs => arg 1; rw [hring_eq]
      simp only [cycPairs, List.cons_append]
      exact linearPairs_change_mid hd (hd :: tl) (List.cons_ne_nil _ _) ring[k] (d :: dr)
        (List.cons_ne_nil _ _) u v

private theorem earClipAuxI_balance :
    ∀ (fuel : Nat) (ring : List (Nat × IPoint)),
    ∀ (ts : List (Nat × Nat × Nat)), earClipAuxI fuel ring = some ts →
    ∀ u v : Nat, sidesBalance ts u v = edgesBalance (cycPairs ring) u v
  | 0, _, _, hts, _, _ => by simp [earClipAuxI] at hts
  | fuel + 1, ring, ts, hts, u, v => by
    by_cases h3 : ring.length < 3
    · simp [earClipAuxI, h3] at hts
    · by_cases hEq3 : ring.length = 3
      · rcases ring with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
        · simp at hEq3
        · simp at hEq3
        · simp at hEq3
        · simp [earClipAuxI] at hts
          by_cases hor : 0 < orientI p0.2 p1.2 p2.2
          · simp [hor] at hts
            subst hts
            simp only [sidesBalance, sideCountI, cycPairs, linearPairs,
              edgesBalance, dirBalance, List.foldl_cons, List.foldl_nil, Int.zero_add]
            push_cast
            omega
          · simp [hor] at hts
        · simp at hEq3
      · simp only [earClipAuxI, h3, hEq3, ↓reduceIte] at hts
        cases hFind : findEarI ring with
        | none => simp [hFind] at hts
        | some k =>
          simp only [hFind] at hts
          have hlt := (findEarI_lt ring k hFind).1
          have h4 : 4 ≤ ring.length := by omega
          have hpi : prevIdx ring.length k < ring.length := by
            simp only [prevIdx, beq_iff_eq]; split_ifs <;> omega
          have hni : nextIdx ring.length k < ring.length := by
            simp only [nextIdx, beq_iff_eq]; split_ifs <;> omega
          simp only [List.getElem?_eq_getElem hpi, List.getElem?_eq_getElem hlt,
            List.getElem?_eq_getElem hni] at hts
          cases hrec : earClipAuxI fuel (ring.eraseIdx k) with
          | none => simp [hrec] at hts
          | some rest =>
            simp only [hrec, Option.some.injEq] at hts
            subst hts
            have ih_res := earClipAuxI_balance fuel (ring.eraseIdx k) rest hrec u v
            have hdiff := cycPairs_eraseIdx ring k hlt h4 u v
            rw [sidesBalance_cons, ih_res, dirBalance_symm ring[nextIdx ring.length k].1
              ring[prevIdx ring.length k].1 u v]
            dsimp only at hdiff ⊢
            omega

private theorem edgesBalance_linearPairs_zip (ps : List IPoint) (hne : ps ≠ [])
    (base : Nat) (first : Nat × IPoint) (hf : first.1 < base ∨ first.1 = base ∧ 2 ≤ ps.length)
    (u v : Nat) :
    edgesBalance (linearPairs first (zipWithIndexAux base ps)) u v =
      (if base + ps.length - 1 == u && first.1 == v then 1 else 0) -
      (if base + ps.length - 1 == v && first.1 == u then 1 else 0) +
      (if base ≤ u ∧ u + 1 < base + ps.length ∧ u + 1 == v then 1 else 0) -
      (if base ≤ v ∧ v + 1 < base + ps.length ∧ v + 1 == u then 1 else 0) := by
  induction ps generalizing base with
  | nil => contradiction
  | cons p ps' ih =>
    cases ps' with
    | nil =>
      simp only [zipWithIndexAux, linearPairs, edgesBalance, List.foldl_cons, List.foldl_nil,
        Int.zero_add, List.length_singleton, dirBalance, Bool.and_eq_true, beq_iff_eq]
      have hlen : ¬ (2 ≤ 1) := by omega
      rcases hf with hf | ⟨_, h2⟩
      · split_ifs <;> omega
      · exact (hlen h2).elim
    | cons q ps'' =>
      have hne' : q :: ps'' ≠ [] := List.cons_ne_nil _ _
      have ih_res := ih hne' (base + 1) (Or.inl (by omega))
      have hstep : linearPairs first (zipWithIndexAux base (p :: q :: ps'')) =
          (base, base + 1) :: linearPairs first (zipWithIndexAux (base + 1) (q :: ps'')) := by
        cases ps'' <;> rfl
      rw [hstep, edgesBalance_cons, ih_res]
      have hlen1 : base + 1 + (q :: ps'').length - 1 = base + (p :: q :: ps'').length - 1 := by
        simp only [List.length_cons]; omega
      have hlen2 : base + 1 + (q :: ps'').length = base + (p :: q :: ps'').length := by
        simp only [List.length_cons]; omega
      rw [hlen1, hlen2]
      simp only [dirBalance, List.length_cons, Bool.and_eq_true, beq_iff_eq] at *
      split_ifs <;> omega

private theorem edgesBalance_zipWithIndex (ps : List IPoint) (h3 : 3 ≤ ps.length)
    (u v : Nat) (hu : u < ps.length) (hv : v < ps.length) :
    edgesBalance (cycPairs (zipWithIndexAux 0 ps)) u v =
      (edgeCountI ps.length u v : Int) - (edgeCountI ps.length v u : Int) := by
  cases ps with
  | nil => simp at h3
  | cons p ps' =>
    have hbal := edgesBalance_linearPairs_zip (p :: ps') (List.cons_ne_nil _ _) 0 (0, p)
      (Or.inr ⟨rfl, by simp only [List.length_cons] at h3 ⊢; omega⟩) u v
    simp only [zipWithIndexAux, cycPairs] at hbal ⊢
    rw [hbal]
    simp only [edgeCountI, Nat.zero_add, List.length_cons, Nat.add_sub_cancel] at h3 hu hv ⊢
    have hn : ps'.length + 1 ≠ 0 := by omega
    simp only [beq_iff_eq, hn, ↓reduceIte]
    have hmod_u : (u + 1) % (ps'.length + 1) = if u + 1 < ps'.length + 1 then u + 1 else 0 := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with h | h
      · have : u + 1 < ps'.length + 1 := by omega
        simp [this, Nat.mod_eq_of_lt]
      · have : ¬ (u + 1 < ps'.length + 1) := by omega
        have heq : u + 1 = ps'.length + 1 := by omega
        simp [heq]
    have hmod_v : (v + 1) % (ps'.length + 1) = if v + 1 < ps'.length + 1 then v + 1 else 0 := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with h | h
      · have : v + 1 < ps'.length + 1 := by omega
        simp [this, Nat.mod_eq_of_lt]
      · have : ¬ (v + 1 < ps'.length + 1) := by omega
        have heq : v + 1 = ps'.length + 1 := by omega
        simp [heq]
    rw [hmod_u, hmod_v]
    simp only [List.length_cons] at *
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hu1 | rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hv1 | rfl
    · have h1 : u + 1 < ps'.length + 1 := by omega
      have h2 : v + 1 < ps'.length + 1 := by omega
      simp [h1, h2]
      split_ifs <;> omega
    · have h1 : u + 1 < ps'.length + 1 := by omega
      simp [h1]
      try split_ifs <;> omega
    · have h2 : v + 1 < ps'.length + 1 := by omega
      simp [h2]
      omega
    · simp

private theorem checkSidesAux_of_bal (n : Nat) (ts : List (Nat × Nat × Nat)) (u : Nat)
    (k : Nat) (hk : k ≤ n)
    (hbal : ∀ v, v < n → sideCountI ts u v + edgeCountI n v u = sideCountI ts v u + edgeCountI n u v) :
    checkSidesAux n ts u k = true := by
  induction k with
  | zero => simp [checkSidesAux]
  | succ k ih =>
    simp only [checkSidesAux, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hbal k (by omega), ih (by omega)⟩

private theorem checkSidesAll_of_bal (n : Nat) (ts : List (Nat × Nat × Nat))
    (k : Nat) (hk : k ≤ n)
    (hbal : ∀ u v, u < n → v < n →
      sideCountI ts u v + edgeCountI n v u = sideCountI ts v u + edgeCountI n u v) :
    checkSidesAll n ts k = true := by
  induction k with
  | zero => simp [checkSidesAll]
  | succ k ih =>
    simp only [checkSidesAll, Bool.and_eq_true]
    exact ⟨checkSidesAux_of_bal n ts k n (Nat.le_refl _) (fun v hv => hbal k v (by omega) hv),
      ih (by omega)⟩

private theorem zipWithIndexAux_length (base : Nat) (ps : List IPoint) :
    (zipWithIndexAux base ps).length = ps.length := by
  induction ps generalizing base with
  | nil => simp [zipWithIndexAux]
  | cons _ _ ih => simp [zipWithIndexAux, ih]

/-- Any triangulation returned by `earClipI` passes `checkTriangulationI`, and
therefore certifies a valid `RawPolygon.IsTriangulation` by `checkTriangulationI_sound`. -/
theorem earClipI_sound (ps : List IPoint) (ts : List (Nat × Nat × Nat))
    (hts : earClipI ps = some ts) :
    checkTriangulationI ps ts = true := by
  have hinv : ∀ x ∈ zipWithIndexAux 0 ps, ps[x.1]? = some x.2 := by
    intro ⟨idx, p⟩ hx
    simpa using (zipWithIndexAux_getElem? 0 ps idx p hx).2
  have hccw := earClipAuxI_all_ccw ps ps.length (zipWithIndexAux 0 ps) hinv ts hts
  have h3 : 3 ≤ ps.length := by
    by_contra hlt
    have hlen : (zipWithIndexAux 0 ps).length < 3 := by
      rw [zipWithIndexAux_length]; omega
    cases hfuel : ps.length with
    | zero => simp [earClipI, hfuel, earClipAuxI] at hts
    | succ fuel => simp [earClipI, hfuel, earClipAuxI, hlen] at hts
  have hbal : ∀ u v, u < ps.length → v < ps.length →
      sideCountI ts u v + edgeCountI ps.length v u = sideCountI ts v u + edgeCountI ps.length u v := by
    intro u v hu hv
    have h1 := earClipAuxI_balance ps.length (zipWithIndexAux 0 ps) ts hts u v
    have h2 := edgesBalance_zipWithIndex ps h3 u v hu hv
    simp only [sidesBalance] at h1
    omega
  simp only [checkTriangulationI, Bool.and_eq_true]
  exact ⟨hccw, checkSidesAll_of_bal ps.length ts ps.length (Nat.le_refl _) hbal⟩

/-! ## Correctness of `isSimpleI` and end-to-end region guarantee -/

theorem IPoint.toPoint2D_injective : Function.Injective IPoint.toPoint2D := by
  intro a b h
  have hx : (a.x : ℝ) = b.x := by simpa using congrArg Point2D.x h
  have hy : (a.y : ℝ) = b.y := by simpa using congrArg Point2D.y h
  cases a
  cases b
  simp only [IPoint.mk.injEq]
  exact ⟨Int.cast_injective hx, Int.cast_injective hy⟩

private theorem checkRowAux_iff (f : Nat → Nat → Bool) (i k₂ : Nat) :
    checkRowAux f i k₂ = true ↔ ∀ j < k₂, f i j = true := by
  induction k₂ with
  | zero => simp [checkRowAux]
  | succ j ih =>
    simp only [checkRowAux, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hf, hall⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact hall m hlt
      · exact hf
    · intro hall
      exact ⟨hall j (Nat.lt_succ_self j), fun m hm => hall m (Nat.lt_succ_of_lt hm)⟩

private theorem checkAllPairsAux_iff (n : Nat) (f : Nat → Nat → Bool) (k₁ : Nat) :
    checkAllPairsAux n f k₁ = true ↔ ∀ i < k₁, ∀ j < n, f i j = true := by
  induction k₁ with
  | zero => simp [checkAllPairsAux]
  | succ i ih =>
    simp only [checkAllPairsAux, Bool.and_eq_true, checkRowAux_iff, ih]
    constructor
    · rintro ⟨hi, hprev⟩ m hm j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact hprev m hlt j hj
      · exact hi j hj
    · intro hall
      exact ⟨fun j hj => hall i (Nat.lt_succ_self i) j hj,
        fun m hm j hj => hall m (Nat.lt_succ_of_lt hm) j hj⟩

private theorem checkAllPairs_iff (n : Nat) (f : Nat → Nat → Bool) :
    checkAllPairs n f = true ↔ ∀ i < n, ∀ j < n, f i j = true :=
  checkAllPairsAux_iff n f n

private theorem disjoint_toSet_iff_not_intersects (s t : Segment) :
    Disjoint s.toSet t.toSet ↔ ¬ Intersects s t := by
  rw [Set.disjoint_iff_inter_eq_empty, Intersects, Set.not_nonempty_iff_eq_empty]

private theorem toRawPolygon_n (ps : List IPoint) : (toRawPolygon ps).n = ps.length := by
  simp [toRawPolygon, RawPolygon.ofList]

private theorem getElem_eq_of_eq {α : Type*} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h
  rfl

private theorem toRawPolygon_vertex (ps : List IPoint) (i : Fin (toRawPolygon ps).n) :
    (toRawPolygon ps).vertex i =
      (ps[i.val]'(by simpa [toRawPolygon_n] using i.isLt)).toPoint2D := by
  let j : Fin (ps.map IPoint.toPoint2D).length := ⟨i.val, i.isLt⟩
  change (ps.map IPoint.toPoint2D).get j = _
  simp only [List.get_eq_getElem, List.getElem_map, j]

private theorem toRawPolygon_next_val (ps : List IPoint) (i : Fin (toRawPolygon ps).n) :
    ((toRawPolygon ps).next i).val = (i.val + 1) % ps.length := by
  unfold RawPolygon.next
  rw [finRotate_val_eq]
  congr 1
  exact toRawPolygon_n ps

private theorem toRawPolygon_edge (ps : List IPoint) (hpos : 0 < ps.length)
    (i : Fin (toRawPolygon ps).n) :
    (toRawPolygon ps).edge i =
      (ISegment.mk
        (ps[i.val]'(by simpa [toRawPolygon_n] using i.isLt))
        (ps[(i.val + 1) % ps.length]'(Nat.mod_lt _ hpos))).toSegment := by
  unfold RawPolygon.edge ISegment.toSegment
  congr 1
  · exact toRawPolygon_vertex ps i
  · rw [toRawPolygon_vertex]
    exact congrArg IPoint.toPoint2D (getElem_eq_of_eq ps _ _ (toRawPolygon_next_val ps i))

/-- `isSimpleI` decides `RawPolygon.IsSimple` for an integer-coordinate polygon. -/
theorem isSimpleI_iff (ps : List IPoint) :
    (toRawPolygon ps).IsSimple ↔ isSimpleI ps = true := by
  by_cases hlt3 : ps.length < 3
  · simp only [isSimpleI, hlt3, ↓reduceIte, Bool.false_eq_true, iff_false]
    intro hS
    have := hS.three_le
    rw [toRawPolygon_n] at this
    omega
  · have h3 : 3 ≤ ps.length := by omega
    have hpos : 0 < ps.length := by omega
    simp only [isSimpleI, hlt3, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      checkAllPairs_iff]
    constructor
    · intro hS
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i hi
        have hmod : (i + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hmod, bne_iff_ne, ne_eq]
        intro heq
        let fi : Fin (toRawPolygon ps).n := ⟨i, by rw [toRawPolygon_n]; exact hi⟩
        have hnd := hS.edge_nondegenerate fi
        rw [Segment.Nondegenerate, toRawPolygon_edge ps hpos fi] at hnd
        dsimp only [ISegment.toSegment] at hnd
        exact hnd (congrArg IPoint.toPoint2D heq)
      · intro i hi
        have hmod1 : (i + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
        have hmod2 : (i + 2) % ps.length < ps.length := Nat.mod_lt _ hpos
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hmod1,
          List.getElem?_eq_getElem hmod2]
        let fi : Fin (toRawPolygon ps).n := ⟨i, by rw [toRawPolygon_n]; exact hi⟩
        have hadj := hS.adjacent_inter fi
        have hnd1 := hS.edge_nondegenerate fi
        have hnd2 := hS.edge_nondegenerate ((toRawPolygon ps).next fi)
        rw [toRawPolygon_edge ps hpos fi] at hadj hnd1
        have he2 : (toRawPolygon ps).edge ((toRawPolygon ps).next fi) =
            (ISegment.mk (ps[(i + 1) % ps.length]'hmod1) (ps[(i + 2) % ps.length]'hmod2)).toSegment := by
          rw [toRawPolygon_edge ps hpos ((toRawPolygon ps).next fi)]
          congr 2
          · exact getElem_eq_of_eq ps _ _ (toRawPolygon_next_val ps fi)
          · apply getElem_eq_of_eq
            rw [toRawPolygon_next_val, Nat.mod_add_mod]
        rw [he2] at hadj hnd2
        have hv : (toRawPolygon ps).vertex ((toRawPolygon ps).next fi) =
            (ps[(i + 1) % ps.length]'hmod1).toPoint2D := by
          rw [toRawPolygon_vertex]
          exact congrArg IPoint.toPoint2D (getElem_eq_of_eq ps _ _ (toRawPolygon_next_val ps fi))
        rw [hv] at hadj
        dsimp only [Segment.Nondegenerate, Segment.toSet, ISegment.toSegment] at hadj hnd1 hnd2
        have hc_not : onSegI ⟨ps[i], ps[(i + 1) % ps.length]⟩ ps[(i + 2) % ps.length] = false := by
          by_contra hc_true
          simp only [Bool.not_eq_false] at hc_true
          have hc_mem : ps[(i + 2) % ps.length].toPoint2D ∈
              segment ℝ ps[i].toPoint2D ps[(i + 1) % ps.length].toPoint2D :=
            (onSegI_iff ⟨ps[i], ps[(i + 1) % ps.length]⟩ ps[(i + 2) % ps.length]).mpr hc_true
          have hc_inter : ps[(i + 2) % ps.length].toPoint2D ∈
              segment ℝ ps[i].toPoint2D ps[(i + 1) % ps.length].toPoint2D ∩
              segment ℝ ps[(i + 1) % ps.length].toPoint2D ps[(i + 2) % ps.length].toPoint2D :=
            ⟨hc_mem, right_mem_segment ℝ _ _⟩
          rw [hadj, Set.mem_singleton_iff] at hc_inter
          exact hnd2 hc_inter.symm
        have ha_not : onSegI ⟨ps[(i + 1) % ps.length], ps[(i + 2) % ps.length]⟩ ps[i] = false := by
          by_contra ha_true
          simp only [Bool.not_eq_false] at ha_true
          have ha_mem : ps[i].toPoint2D ∈
              segment ℝ ps[(i + 1) % ps.length].toPoint2D ps[(i + 2) % ps.length].toPoint2D :=
            (onSegI_iff ⟨ps[(i + 1) % ps.length], ps[(i + 2) % ps.length]⟩ ps[i]).mpr ha_true
          have ha_inter : ps[i].toPoint2D ∈
              segment ℝ ps[i].toPoint2D ps[(i + 1) % ps.length].toPoint2D ∩
              segment ℝ ps[(i + 1) % ps.length].toPoint2D ps[(i + 2) % ps.length].toPoint2D :=
            ⟨left_mem_segment ℝ _ _, ha_mem⟩
          rw [hadj, Set.mem_singleton_iff] at ha_inter
          exact hnd1 ha_inter
        simp [hc_not, ha_not]
      · intro i hi j hj
        split_ifs with hcond
        · simp only [decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨hij, hni⟩, hnj⟩ := hcond
          have hmodi : (i + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
          have hmodj : (j + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
          simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hmodi,
            List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hmodj, Bool.not_eq_true']
          let fi : Fin (toRawPolygon ps).n := ⟨i, by rw [toRawPolygon_n]; exact hi⟩
          let fj : Fin (toRawPolygon ps).n := ⟨j, by rw [toRawPolygon_n]; exact hj⟩
          have hdisj := hS.nonadjacent_disjoint fi fj
            (fun e => Nat.ne_of_lt hij (congrArg Fin.val e))
            (fun e => hni (by simpa [toRawPolygon_next_val] using congrArg Fin.val e))
            (fun e => hnj (by simpa [toRawPolygon_next_val] using congrArg Fin.val e))
          rw [toRawPolygon_edge ps hpos fi, toRawPolygon_edge ps hpos fj,
            disjoint_toSet_iff_not_intersects, intersects_iff_intersectTestI] at hdisj
          exact Bool.eq_false_iff.mpr hdisj
        · rfl
    · rintro ⟨⟨hnd, hadj⟩, hnonadj⟩
      refine ⟨by rw [toRawPolygon_n]; exact h3, ?_, ?_, ?_⟩
      · intro fi
        have hi : fi.val < ps.length := by simpa [toRawPolygon_n] using fi.isLt
        have hmod : (fi.val + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
        have h1 := hnd fi.val hi
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hmod,
          bne_iff_ne, ne_eq] at h1
        rw [Segment.Nondegenerate, toRawPolygon_edge ps hpos fi]
        dsimp only [ISegment.toSegment]
        intro heq
        exact h1 (IPoint.toPoint2D_injective heq)
      · intro fi
        have hi : fi.val < ps.length := by simpa [toRawPolygon_n] using fi.isLt
        have hmod1 : (fi.val + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
        have hmod2 : (fi.val + 2) % ps.length < ps.length := Nat.mod_lt _ hpos
        have h1 := hadj fi.val hi
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hmod1,
          List.getElem?_eq_getElem hmod2, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
          ne_eq, Bool.not_eq_true'] at h1
        rw [toRawPolygon_edge ps hpos fi]
        have he2 : (toRawPolygon ps).edge ((toRawPolygon ps).next fi) =
            (ISegment.mk (ps[(fi.val + 1) % ps.length]'hmod1)
              (ps[(fi.val + 2) % ps.length]'hmod2)).toSegment := by
          rw [toRawPolygon_edge ps hpos ((toRawPolygon ps).next fi)]
          congr 2
          · exact getElem_eq_of_eq ps _ _ (toRawPolygon_next_val ps fi)
          · apply getElem_eq_of_eq
            rw [toRawPolygon_next_val, Nat.mod_add_mod]
        rw [he2]
        have hv : (toRawPolygon ps).vertex ((toRawPolygon ps).next fi) =
            (ps[(fi.val + 1) % ps.length]'hmod1).toPoint2D := by
          rw [toRawPolygon_vertex]
          exact congrArg IPoint.toPoint2D (getElem_eq_of_eq ps _ _ (toRawPolygon_next_val ps fi))
        rw [hv]
        dsimp only [Segment.toSet, ISegment.toSegment]
        rcases h1 with hor | ⟨hc, ha⟩
        · apply Triangle.segment_inter_segment_eq
          rw [orient_toPoint2D]
          exact Int.cast_ne_zero.mpr hor
        · apply Triangle.segment_inter_segment_eq_of_not_mem
          · intro ha_mem
            have := (onSegI_iff ⟨ps[(fi.val + 1) % ps.length], ps[(fi.val + 2) % ps.length]⟩
              ps[fi.val]).mp ha_mem
            rw [ha] at this
            cases this
          · intro hc_mem
            have := (onSegI_iff ⟨ps[fi.val], ps[(fi.val + 1) % ps.length]⟩
              ps[(fi.val + 2) % ps.length]).mp hc_mem
            rw [hc] at this
            cases this
      · have hpair : ∀ (u v : Fin (toRawPolygon ps).n),
            u.val < v.val → (toRawPolygon ps).next u ≠ v → (toRawPolygon ps).next v ≠ u →
            Disjoint ((toRawPolygon ps).edge u).toSet ((toRawPolygon ps).edge v).toSet := by
          intro u v huv hnu hnv
          have hu : u.val < ps.length := by simpa [toRawPolygon_n] using u.isLt
          have hv : v.val < ps.length := by simpa [toRawPolygon_n] using v.isLt
          have hmodu : (u.val + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
          have hmodv : (v.val + 1) % ps.length < ps.length := Nat.mod_lt _ hpos
          have hnu' : (u.val + 1) % ps.length ≠ v.val := fun e =>
            hnu (Fin.ext (by simpa [toRawPolygon_next_val] using e))
          have hnv' : (v.val + 1) % ps.length ≠ u.val := fun e =>
            hnv (Fin.ext (by simpa [toRawPolygon_next_val] using e))
          have hcheck := hnonadj u.val hu v.val hv
          split_ifs at hcheck with hcond
          · simp only [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hmodu,
              List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hmodv,
              Bool.not_eq_true'] at hcheck
            rw [toRawPolygon_edge ps hpos u, toRawPolygon_edge ps hpos v,
              disjoint_toSet_iff_not_intersects, intersects_iff_intersectTestI, hcheck]
            decide
          · exact absurd ⟨⟨decide_eq_true huv, bne_iff_ne.mpr hnu'⟩, bne_iff_ne.mpr hnv'⟩ hcond
        intro fi fj hij hni hnj
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hpair fi fj hlt hni hnj
        · exact (hpair fj fi hgt hnj hni).symm

/-- End-to-end guarantee for integer ear clipping: if `isSimpleI ps = true` and
`earClipI ps = some ts`, then `(toRawPolygon ps).IsSimple` holds and `ts` lifts
to a valid `IsTriangulation` whose closed triangles cover `(toRawPolygon ps).region`
with pairwise disjoint interiors. -/
theorem earClipI_region_and_disjoint {ps : List IPoint} {ts : List (Nat × Nat × Nat)}
    (hS : isSimpleI ps = true) (hClip : earClipI ps = some ts) :
    (toRawPolygon ps).IsSimple ∧
    ∃ tsFin : List (Fin (toRawPolygon ps).n × Fin (toRawPolygon ps).n × Fin (toRawPolygon ps).n),
      (tsFin.map fun t => (t.1.val, t.2.1.val, t.2.2.val)) = ts ∧
      (toRawPolygon ps).IsTriangulation tsFin ∧
      (∀ p : Point2D, p ∈ (toRawPolygon ps).region ↔
        ∃ t ∈ tsFin, p ∈ ((toRawPolygon ps).idxTriangle t).toSet) ∧
      tsFin.Pairwise fun t t' =>
        Disjoint (interior ((toRawPolygon ps).idxTriangle t).toSet)
          (interior ((toRawPolygon ps).idxTriangle t').toSet) := by
  have hSimple : (toRawPolygon ps).IsSimple := (isSimpleI_iff ps).mpr hS
  obtain ⟨tsFin, hmap, hTri⟩ := checkTriangulationI_sound (earClipI_sound ps ts hClip)
  exact ⟨hSimple, tsFin, hmap, hTri, fun _ => hTri.mem_region_iff hSimple,
    hTri.pairwise_disjoint hSimple⟩

end ComputationalGeometry
