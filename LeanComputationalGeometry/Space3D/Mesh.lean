import Mathlib

/-!
# Combinatorial triangle meshes: closed, oriented, manifold are different conditions

A triangle mesh is a list of faces, each an ordered triple of vertex indices
(`Mesh`). The conditions a mesh validator checks are kept apart, each an
executable `Bool` test whose meaning is stated:

* `Closed`: every undirected edge lies in exactly two faces (the
  combinatorial form of watertightness);
* `Oriented`: no directed edge occurs twice, so neighbouring faces induce
  opposite directions on their common edge (consistent orientation);
* `vertexManifold`: the link of every vertex (the edges opposite to it in its
  faces) is connected; for a closed mesh this rules out vertices where two
  surface sheets touch;
* `eulerChar = V − E + F`.

Facts, by kernel evaluation (`decide`):

* the tetrahedron and the octahedron are closed, oriented and have `χ = 2`
  (`tetra_valid`, `octa_valid`);
* **closed does not imply oriented**: the tetrahedron with one face reversed
  (`tetra_flipped`);
* **closed and oriented do not imply manifold**: two tetrahedra sharing one
  vertex (`bowtie`): closed, oriented, `χ = 3`, and the shared vertex's link is
  two disjoint triangles.

Geometric conditions are separate again: a combinatorially valid mesh can
self-intersect once vertices get coordinates, and a valid one need not bound
the intended solid. Neither is decided here (see the triangle–triangle tests
of `TriTri.lean`).
-/

namespace ComputationalGeometry.Meshes

/-- A face: three vertex indices in order. -/
abbrev Face := ℕ × ℕ × ℕ

/-- A mesh: a list of faces. -/
abbrev Mesh := List Face

/-- The directed edges of a face. -/
def Face.dedges (f : Face) : List (ℕ × ℕ) := [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

/-- All directed edges of a mesh. -/
def dedges (m : Mesh) : List (ℕ × ℕ) := m.flatMap Face.dedges

/-- Undirected edge as a sorted pair. -/
def undir (e : ℕ × ℕ) : ℕ × ℕ := if e.1 ≤ e.2 then e else (e.2, e.1)

/-- Number of faces containing an undirected edge. -/
def edgeCount (m : Mesh) (e : ℕ × ℕ) : ℕ := ((dedges m).map undir).count (undir e)

/-- Every undirected edge lies in exactly two faces. -/
def Closed (m : Mesh) : Bool := (dedges m).all fun e => edgeCount m e == 2

/-- No directed edge occurs twice. -/
def Oriented (m : Mesh) : Bool := (dedges m).all fun e => (dedges m).count e == 1

/-- The vertices used. -/
def vertices (m : Mesh) : List ℕ := (m.flatMap fun f => [f.1, f.2.1, f.2.2]).dedup

/-- The undirected edges. -/
def edges (m : Mesh) : List (ℕ × ℕ) := ((dedges m).map undir).dedup

/-- The Euler characteristic `V − E + F`. -/
def eulerChar (m : Mesh) : ℤ := (vertices m).length - (edges m).length + m.length

/-- The link of vertex `v`: for each face at `v`, the opposite edge. -/
def link (m : Mesh) (v : ℕ) : List (ℕ × ℕ) :=
  m.filterMap fun f =>
    if f.1 = v then some (f.2.1, f.2.2) else if f.2.1 = v then some (f.2.2, f.1)
    else if f.2.2 = v then some (f.1, f.2.1) else none

/-- Vertices reachable from `a` in the link graph within `k` steps. -/
def reach (L : List (ℕ × ℕ)) : ℕ → ℕ → List ℕ
  | 0, a => [a]
  | k + 1, a =>
    let r := reach L k a
    (r ++ (L.filterMap fun e => if e.1 ∈ r then some e.2 else if e.2 ∈ r then some e.1 else none)).dedup

/-- The link of `v` is connected (all its vertices reachable from one). -/
def linkConnected (m : Mesh) (v : ℕ) : Bool :=
  match link m v with
  | [] => true
  | e :: es =>
    let L := e :: es
    let vs := (L.flatMap fun e => [e.1, e.2]).dedup
    vs.all fun w => w ∈ reach L vs.length e.1

/-- Every vertex has a connected link. -/
def vertexManifold (m : Mesh) : Bool := (vertices m).all fun v => linkConnected m v

/-- The tetrahedron, outward oriented. -/
def tetra : Mesh := [(0, 2, 1), (0, 1, 3), (1, 2, 3), (0, 3, 2)]

/-- The octahedron. -/
def octa : Mesh :=
  [(0, 2, 4), (2, 1, 4), (1, 3, 4), (3, 0, 4), (2, 0, 5), (1, 2, 5), (3, 1, 5), (0, 3, 5)]

theorem tetra_valid :
    Closed tetra = true ∧ Oriented tetra = true ∧ vertexManifold tetra = true ∧ eulerChar tetra = 2 := by
  decide

theorem octa_valid :
    Closed octa = true ∧ Oriented octa = true ∧ vertexManifold octa = true ∧ eulerChar octa = 2 := by
  decide

/-- **Closed does not imply oriented**: one face of the tetrahedron reversed. -/
theorem tetra_flipped :
    Closed [(0, 1, 2), (0, 1, 3), (1, 2, 3), (0, 3, 2)] = true ∧
      Oriented [(0, 1, 2), (0, 1, 3), (1, 2, 3), (0, 3, 2)] = false := by
  decide

/-- Two tetrahedra glued at vertex `0`. -/
def bowtie : Mesh :=
  [(0, 2, 1), (0, 1, 3), (1, 2, 3), (0, 3, 2), (0, 5, 4), (0, 4, 6), (4, 5, 6), (0, 6, 5)]

/-- **Closed and oriented do not imply manifold.** -/
theorem bowtie_not_manifold :
    Closed bowtie = true ∧ Oriented bowtie = true ∧ eulerChar bowtie = 3 ∧
      linkConnected bowtie 0 = false ∧ vertexManifold bowtie = false := by
  decide

end ComputationalGeometry.Meshes
