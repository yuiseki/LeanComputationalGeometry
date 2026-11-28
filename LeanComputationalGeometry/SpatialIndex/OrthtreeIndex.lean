import LeanComputationalGeometry.SpatialIndex.Orthtree

/-!
# Point-region `2^d`-trees: orthogonal range reporting

A point-region (PR) `2^d`-tree over grid points `Fin d → ℕ`: a leaf holds a list of points, an
inner node has `2^d` children, one for each child cell of its cell (`OCell.child`). The cell of a
node is not stored; it is passed down by the query (`l` and `a` below). A box is
`NBox d` (closed, `lo hi : Fin d → ℕ`).

* `PRTree.Inv`: every point stored under a node lies in the node's cell;
* `PRTree.mem_rangeQuery_iff`: on a tree with the invariant, the range query, which descends only
  into children whose cell meets the box (`NBox.Meets`), reports exactly the stored points in the
  box;
* `PRTree.build`: split every cell holding more than `cap` points, down to unit cells;
  `build_spec`: the built tree has the invariant and holds exactly the input points;
  `mem_rangeQuery_build`: sound and complete range reporting over the grid `[0, 2^k)^d`.

Correctness only; no bound on the number of visited nodes is claimed.
-/

namespace ComputationalGeometry

/-- A closed box of grid points. -/
structure NBox (d : ℕ) where
  lo : Fin d → ℕ
  hi : Fin d → ℕ

namespace NBox

variable {d : ℕ}

/-- `p` lies in the box. -/
def Mem (B : NBox d) (p : Fin d → ℕ) : Prop := ∀ i, B.lo i ≤ p i ∧ p i ≤ B.hi i

instance (B : NBox d) (p : Fin d → ℕ) : Decidable (B.Mem p) := by unfold Mem; infer_instance

/-- The box meets the level-`l` cell `a`. -/
def Meets (B : NBox d) (l : ℕ) (a : Fin d → ℕ) : Prop :=
  ∀ i, B.lo i < 2 ^ l * (a i + 1) ∧ 2 ^ l * a i ≤ B.hi i

instance (B : NBox d) (l : ℕ) (a : Fin d → ℕ) : Decidable (B.Meets l a) := by
  unfold Meets; infer_instance

/-- A point in both the cell and the box witnesses that they meet. -/
theorem meets_of_mem {B : NBox d} {l : ℕ} {a p : Fin d → ℕ} (hc : (OCell.mk l a).Mem p)
    (hB : B.Mem p) : B.Meets l a := by
  intro i
  have h := hc i
  simp only at h
  rw [div_eq_iff_mem_Ico (by positivity)] at h
  have := hB i
  constructor
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

end NBox

/-- A point-region `2^d`-tree. -/
inductive PRTree (d : ℕ)
  | leaf (pts : List (Fin d → ℕ))
  | node (kids : Fin (2 ^ d) → PRTree d)

namespace PRTree

variable {d : ℕ}

/-- The stored points. -/
def elems : PRTree d → List (Fin d → ℕ)
  | leaf pts => pts
  | node kids => (List.ofFn fun q => elems (kids q)).flatten

/-- Every point stored under a node lies in that node's cell (level `l`, index `a`). -/
def Inv : PRTree d → ℕ → (Fin d → ℕ) → Prop
  | leaf pts, l, a => ∀ p ∈ pts, (OCell.mk l a).Mem p
  | node _, 0, _ => False
  | node kids, l + 1, a => ∀ q : Fin (2 ^ d), Inv (kids q) l (OCell.child l a q).idx

/-- The stored points in the box, visiting only children whose cell meets the box. -/
def rangeQuery : PRTree d → ℕ → (Fin d → ℕ) → NBox d → List (Fin d → ℕ)
  | leaf pts, _, _, B => pts.filter fun p => decide (B.Mem p)
  | node _, 0, _, _ => []
  | node kids, l + 1, a, B =>
    (List.ofFn fun q : Fin (2 ^ d) =>
      if B.Meets l (OCell.child l a q).idx then rangeQuery (kids q) l (OCell.child l a q).idx B
      else []).flatten

theorem mem_of_inv : ∀ (t : PRTree d) (l : ℕ) (a : Fin d → ℕ), t.Inv l a →
    ∀ p ∈ t.elems, (OCell.mk l a).Mem p
  | leaf pts, _, _, h => h
  | node _, 0, _, h => h.elim
  | node kids, l + 1, a, h => by
    intro p hp
    simp only [elems, List.mem_flatten, List.mem_ofFn] at hp
    obtain ⟨_, ⟨q, rfl⟩, hp⟩ := hp
    have := mem_of_inv (kids q) l _ (h q) p hp
    have hpar := OCell.mem_parent this
    rwa [show (OCell.mk l (OCell.child l a q).idx) = OCell.child l a q from rfl,
      OCell.child_parent] at hpar

/-- **Correctness of range reporting** on a tree with the invariant. -/
theorem mem_rangeQuery_iff : ∀ (t : PRTree d) (l : ℕ) (a : Fin d → ℕ), t.Inv l a →
    ∀ (B : NBox d) (p : Fin d → ℕ), p ∈ t.rangeQuery l a B ↔ p ∈ t.elems ∧ B.Mem p
  | leaf pts, _, _, _, B, p => by simp [rangeQuery, elems]
  | node _, 0, _, h, _, _ => h.elim
  | node kids, l + 1, a, h, B, p => by
    simp only [rangeQuery, elems, List.mem_flatten, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hp⟩
      split_ifs at hp
      · obtain ⟨h1, h2⟩ := (mem_rangeQuery_iff (kids q) l _ (h q) B p).mp hp
        exact ⟨⟨_, ⟨q, rfl⟩, h1⟩, h2⟩
      · simp at hp
    · rintro ⟨⟨_, ⟨q, rfl⟩, hp⟩, hB⟩
      refine ⟨_, ⟨q, rfl⟩, ?_⟩
      rw [ite_eq_left (NBox.meets_of_mem (mem_of_inv (kids q) l _ (h q) p hp) hB)]
      exact (mem_rangeQuery_iff (kids q) l _ (h q) B p).mpr ⟨hp, hB⟩

/-- Build with leaf capacity `cap`: a cell holding more than `cap` points is split, down to unit
cells. -/
def build (cap : ℕ) : ℕ → (Fin d → ℕ) → List (Fin d → ℕ) → PRTree d
  | 0, _, pts => leaf pts
  | l + 1, a, pts =>
    if pts.length ≤ cap then leaf pts
    else node fun q => build cap l (OCell.child l a q).idx
      (pts.filter fun p => decide ((OCell.child l a q).Mem p))

theorem mem_iff_exists_fin_child (l : ℕ) (a p : Fin d → ℕ) :
    (OCell.mk (l + 1) a).Mem p ↔ ∃ q : Fin (2 ^ d), (OCell.child l a q).Mem p := by
  rw [OCell.mem_iff_exists_child (by simp)]
  simp only [OCell.children, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩; exact ⟨⟨q, hq⟩, h⟩
  · rintro ⟨q, h⟩; exact ⟨_, ⟨q, q.2, rfl⟩, h⟩

theorem build_spec (cap : ℕ) : ∀ (l : ℕ) (a : Fin d → ℕ) (pts : List (Fin d → ℕ)),
    (∀ p ∈ pts, (OCell.mk l a).Mem p) →
    (build cap l a pts).Inv l a ∧ ∀ p, p ∈ (build cap l a pts).elems ↔ p ∈ pts
  | 0, a, pts, h => ⟨h, fun _ => Iff.rfl⟩
  | l + 1, a, pts, h => by
    unfold build
    split_ifs
    · exact ⟨h, fun _ => Iff.rfl⟩
    · have ih := fun q : Fin (2 ^ d) => build_spec cap l (OCell.child l a q).idx
        (pts.filter fun p => decide ((OCell.child l a q).Mem p))
        (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
      refine ⟨fun q => (ih q).1, fun p => ?_⟩
      simp only [elems, List.mem_flatten, List.mem_ofFn]
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, hp⟩
        exact (List.mem_filter.mp (((ih q).2 p).mp hp)).1
      · intro hp
        obtain ⟨q, hq⟩ := (mem_iff_exists_fin_child l a p).mp (h p hp)
        refine ⟨_, ⟨q, rfl⟩, ((ih q).2 p).mpr (List.mem_filter.mpr ⟨hp, by simpa using hq⟩)⟩

/-- The root cell of the level-`k` grid is `[0, 2^k)^d`. -/
theorem mem_root_iff (k : ℕ) (p : Fin d → ℕ) :
    (OCell.mk k fun _ => 0).Mem p ↔ ∀ i, p i < 2 ^ k := by
  simp only [OCell.Mem, Nat.div_eq_zero_iff]
  constructor
  · intro h i; rcases h i with h | h
    · exact absurd h (by positivity)
    · exact h
  · intro h i; exact Or.inr (h i)

/-- **Range reporting on a built `2^d`-tree** reports exactly the input points in the box. -/
theorem mem_rangeQuery_build (cap k : ℕ) (pts : List (Fin d → ℕ)) (hpts : ∀ p ∈ pts, ∀ i, p i < 2 ^ k)
    (B : NBox d) (p : Fin d → ℕ) :
    p ∈ (build cap k (fun _ => 0) pts).rangeQuery k (fun _ => 0) B ↔ p ∈ pts ∧ B.Mem p := by
  have hs := build_spec cap k (fun _ => 0) pts fun p hp => (mem_root_iff k p).mpr (hpts p hp)
  rw [mem_rangeQuery_iff _ _ _ hs.1, hs.2]

end PRTree

end ComputationalGeometry
