import LeanComputationalGeometry.SpatialIndex.MortonD

/-!
# `2^d`-trees: the hierarchical partition of the grid (quadtree, octree, …)

A cell `OCell d` of level `l` with index `a : Fin d → ℕ` is the aligned cube
`∏ i, [a i * 2^l, (a i + 1) * 2^l)` of grid points; level `0` cells are single points. For `d = 2`
these are quadtree cells, for `d = 3` octree cells. (The 2-D tile pyramid itself lives in
LeanGeodesy, `Geodesy.Tiles`; this file is the `d`-dimensional version.)

Proved:

* `mem_parent`, `child_parent`, `mem_children_iff`: the `2^d` children (`children`, in Morton
  order of their child digit) are exactly the cells one level down whose parent is the cell;
* `mem_iff_exists_child`, `children_disjoint`, `length_children`, `children_nodup`: the children
  partition the parent;
* `contains_iff_subset`: the arithmetic containment test `Contains` is set inclusion (for `d ≥ 1`);
* `mem_iff_code_mem_Ico`, `contains_iff_code_prefix`, `code_child`: with the Morton code of a cell,
  the points of a cell form one code interval, containment is "the code of the smaller cell has the
  code of the larger as a prefix (in base `2^d`)", and the code of child `q` is `2^d * code + q`.

Adjacency of cells in `d` dimensions is not treated here (see `l1D` in `MortonD.lean`).
-/

namespace ComputationalGeometry

/-- A cell of a `2^d`-tree: level `lvl` (side `2^lvl`) and index `idx`. -/
structure OCell (d : ℕ) where
  lvl : ℕ
  idx : Fin d → ℕ
  deriving DecidableEq

namespace OCell

variable {d : ℕ}

/-- The grid point `x` lies in the cell. -/
def Mem (c : OCell d) (x : Fin d → ℕ) : Prop := ∀ i, x i / 2 ^ c.lvl = c.idx i

instance (c : OCell d) (x : Fin d → ℕ) : Decidable (c.Mem x) := by unfold Mem; infer_instance

/-- The parent cell, one level up. -/
def parent (c : OCell d) : OCell d := ⟨c.lvl + 1, fun i => c.idx i / 2⟩

/-- Child number `q < 2^d` of the level-`l + 1` cell `a`: bit `i` of `q` picks the half on
axis `i`. -/
def child (l : ℕ) (a : Fin d → ℕ) (q : ℕ) : OCell d := ⟨l, fun i => 2 * a i + q / 2 ^ (i : ℕ) % 2⟩

/-- The `2^d` children (none for a level-`0` cell). -/
def children : OCell d → List (OCell d)
  | ⟨0, _⟩ => []
  | ⟨l + 1, a⟩ => (List.range (2 ^ d)).map (child l a)

/-- `c'` contains `c`: `c` is at most as large and lies under `c'`. -/
def Contains (c' c : OCell d) : Prop :=
  c.lvl ≤ c'.lvl ∧ ∀ i, c.idx i / 2 ^ (c'.lvl - c.lvl) = c'.idx i

instance (c' c : OCell d) : Decidable (c'.Contains c) := by unfold Contains; infer_instance

/-- The Morton code of a cell in the level-`k` grid. -/
def code (k : ℕ) (c : OCell d) : ℕ := mortonD d (k - c.lvl) c.idx

theorem mem_parent {c : OCell d} {x : Fin d → ℕ} (h : c.Mem x) : c.parent.Mem x := by
  intro i
  simp only [parent, pow_succ, ← Nat.div_div_eq_div_mul, h i]

theorem eq_of_mem {c c' : OCell d} {x : Fin d → ℕ} (h : c.Mem x) (h' : c'.Mem x)
    (hl : c.lvl = c'.lvl) : c = c' := by
  obtain ⟨l, a⟩ := c; obtain ⟨l', a'⟩ := c'
  simp only [Mem] at h h' hl; subst hl
  congr 1; funext i; rw [← h i, ← h' i]

theorem child_parent (l : ℕ) (a : Fin d → ℕ) (q : ℕ) : (child l a q).parent = ⟨l + 1, a⟩ := by
  simp only [child, parent, mk.injEq, true_and]
  funext i; omega

theorem childDigitD_child (l : ℕ) (a : Fin d → ℕ) {q : ℕ} (hq : q < 2 ^ d) :
    childDigitD d (child l a q).idx = q := by
  rw [childDigitD_congr (y := fun i => q / 2 ^ (i : ℕ) % 2), childDigitD_bits, Nat.mod_eq_of_lt hq]
  intro i; simp only [child]; omega

theorem mem_children_iff {c ch : OCell d} :
    ch ∈ c.children ↔ ch.lvl + 1 = c.lvl ∧ ch.parent = c := by
  obtain ⟨l, a⟩ := c
  cases l with
  | zero => simp [children]
  | succ l =>
    simp only [children, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨q, -, rfl⟩; exact ⟨rfl, child_parent l a q⟩
    · rintro ⟨hl, hp⟩
      obtain ⟨l', b⟩ := ch
      simp only [parent, mk.injEq] at hl hp
      obtain ⟨-, hp⟩ := hp
      refine ⟨childDigitD d b, childDigitD_lt d b, ?_⟩
      simp only [child, mk.injEq]
      refine ⟨by omega, funext fun i => ?_⟩
      rw [childDigitD_bit, ← hp]; beta_reduce; omega

/-- **The children cover the parent.** -/
theorem mem_iff_exists_child {c : OCell d} (hc : 0 < c.lvl) (x : Fin d → ℕ) :
    c.Mem x ↔ ∃ ch ∈ c.children, ch.Mem x := by
  constructor
  · intro h
    refine ⟨⟨c.lvl - 1, fun i => x i / 2 ^ (c.lvl - 1)⟩, ?_, fun i => rfl⟩
    rw [mem_children_iff]
    refine ⟨by simp; omega, ?_⟩
    obtain ⟨l, a⟩ := c
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by simp at hc; omega⟩
    simp only [parent, Nat.add_sub_cancel, mk.injEq, true_and]
    funext i
    rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact h i
  · rintro ⟨ch, hch, hm⟩
    rw [mem_children_iff] at hch
    rw [← hch.2]; exact mem_parent hm

/-- **The children are disjoint.** -/
theorem children_disjoint {c ch ch' : OCell d} (h : ch ∈ c.children) (h' : ch' ∈ c.children)
    {x : Fin d → ℕ} (hx : ch.Mem x) (hx' : ch'.Mem x) : ch = ch' := by
  rw [mem_children_iff] at h h'
  exact eq_of_mem hx hx' (by omega)

theorem length_children {c : OCell d} (hc : 0 < c.lvl) : c.children.length = 2 ^ d := by
  obtain ⟨l, a⟩ := c
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by simp at hc; omega⟩
  simp [children]

theorem children_nodup (c : OCell d) : c.children.Nodup := by
  obtain ⟨l, a⟩ := c
  cases l with
  | zero => simp [children]
  | succ l =>
    refine (List.nodup_range).map_on fun q hq q' hq' h => ?_
    rw [List.mem_range] at hq hq'
    rw [← childDigitD_child l a hq, ← childDigitD_child l a hq', h]

theorem mem_offset (c : OCell d) {r : Fin d → ℕ} (hr : ∀ i, r i < 2 ^ c.lvl) :
    c.Mem fun i => 2 ^ c.lvl * c.idx i + r i := by
  intro i
  simp only [Nat.mul_add_div (by positivity : 0 < 2 ^ c.lvl), Nat.div_eq_of_lt (hr i), add_zero]

/-- **Containment is inclusion of point sets** (dimension `d ≥ 1`). -/
theorem contains_iff_subset (hd : 0 < d) (c' c : OCell d) :
    c'.Contains c ↔ ∀ x, c.Mem x → c'.Mem x := by
  constructor
  · rintro ⟨hl, hx⟩ x h i
    have e : 2 ^ c'.lvl = 2 ^ c.lvl * 2 ^ (c'.lvl - c.lvl) := by
      rw [← pow_add, Nat.add_sub_cancel' hl]
    rw [e, ← Nat.div_div_eq_div_mul, h i, hx i]
  · intro h
    have h0 := h _ (c.mem_offset (r := fun _ => 0) fun _ => by positivity)
    simp only [add_zero] at h0
    have hl : c.lvl ≤ c'.lvl := by
      by_contra hlt
      push Not at hlt
      have hlt' : 2 ^ c'.lvl < 2 ^ c.lvl := Nat.pow_lt_pow_right (by norm_num) hlt
      have h1 := h _ (c.mem_offset (r := fun _ => 2 ^ c'.lvl) fun _ => hlt')
      have e : 2 ^ c.lvl = 2 ^ c'.lvl * 2 ^ (c.lvl - c'.lvl) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      let i₀ : Fin d := ⟨0, hd⟩
      have a0 : 2 ^ c.lvl * c.idx i₀ / 2 ^ c'.lvl = c'.idx i₀ := h0 i₀
      have a1 : (2 ^ c.lvl * c.idx i₀ + 2 ^ c'.lvl) / 2 ^ c'.lvl = c'.idx i₀ := h1 i₀
      have p : 0 < 2 ^ c'.lvl := by positivity
      rw [e, mul_assoc, Nat.mul_div_cancel_left _ p] at a0
      rw [e, mul_assoc, show 2 ^ c'.lvl * (2 ^ (c.lvl - c'.lvl) * c.idx i₀) + 2 ^ c'.lvl =
        2 ^ c'.lvl * (2 ^ (c.lvl - c'.lvl) * c.idx i₀ + 1) by ring, Nat.mul_div_cancel_left _ p] at a1
      omega
    have e : 2 ^ c'.lvl = 2 ^ c.lvl * 2 ^ (c'.lvl - c.lvl) := by
      rw [← pow_add, Nat.add_sub_cancel' hl]
    refine ⟨hl, fun i => ?_⟩
    have a0 : 2 ^ c.lvl * c.idx i / 2 ^ c'.lvl = c'.idx i := h0 i
    rwa [e, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)] at a0

/-- `c` is a cell of the level-`k` grid `[0, 2^k)^d`. -/
def InGrid (k : ℕ) (c : OCell d) : Prop := c.lvl ≤ k ∧ ∀ i, c.idx i < 2 ^ (k - c.lvl)

theorem mem_iff_code_mem_Ico {k : ℕ} {c : OCell d} (hc : c.InGrid k) {x : Fin d → ℕ}
    (hx : ∀ i, x i < 2 ^ k) :
    c.Mem x ↔ c.code k * 2 ^ (d * c.lvl) ≤ mortonD d k x ∧
      mortonD d k x < (c.code k + 1) * 2 ^ (d * c.lvl) :=
  mem_cell_iff_mortonD_mem_Ico hc.1 hx hc.2

/-- **Containment ↔ code prefix.** -/
theorem contains_iff_code_prefix {k : ℕ} {c c' : OCell d} (hc : c.InGrid k) (hc' : c'.InGrid k)
    (hl : c.lvl ≤ c'.lvl) :
    c'.Contains c ↔ c.code k / 2 ^ (d * (c'.lvl - c.lvl)) = c'.code k := by
  have := hc.1; have := hc'.1
  unfold code
  rw [mortonD_div_pow (by omega : c'.lvl - c.lvl ≤ k - c.lvl),
    show k - c.lvl - (c'.lvl - c.lvl) = k - c'.lvl by omega]
  constructor
  · rintro ⟨-, h⟩; congr 1; funext i; exact h i
  · intro h
    refine ⟨hl, fun i => congrFun (mortonD_inj (fun i => ?_) hc'.2 h) i⟩
    rw [show k - c'.lvl = k - c.lvl - (c'.lvl - c.lvl) by omega]
    exact div_pow_lt (by omega) (hc.2 i)

theorem code_child {k l : ℕ} (hl : l + 1 ≤ k) (a : Fin d → ℕ) {q : ℕ} (hq : q < 2 ^ d) :
    (child l a q).code k = 2 ^ d * (OCell.mk (l + 1) a).code k + q := by
  unfold code child
  simp only
  rw [show k - l = (k - (l + 1)) + 1 by omega, mortonD]
  congr 1
  · congr 2; funext i; omega
  · exact childDigitD_child l a hq

end OCell

end ComputationalGeometry
