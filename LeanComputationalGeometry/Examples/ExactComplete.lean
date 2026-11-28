import LeanComputationalGeometry.ExactEarClipComplete
import LeanComputationalGeometry.Examples.Exact

/-!
# Completeness of integer ear clipping, worked

`earClipI_complete` guarantees, from simplicity and orientation alone (both decided by `decide`),
that `earClipI` returns `n - 2` triangles; the triangles are not computed for the proof.
`earClipI_isSome_iff` says that on a simple ring the only way to fail is to be clockwise.

- the square with two vertices going straight on (consecutive collinear vertices): `6 - 2 = 4`
  triangles;
- an eight-vertex star with four reflex vertices, and the comb, by the theorem alone;
- the clockwise L: simple, but `earClipI` fails, and must fail;
- degenerate rings (collinear, too short) are not simple, so the theorem says nothing about them.
-/

namespace ComputationalGeometry.Examples.ExactComplete

open ComputationalGeometry ComputationalGeometry.Examples.Exact

/-- Consecutive collinear vertices: completeness gives `4` triangles. -/
example : ∃ ts, earClipI squareMidI = some ts ∧ ts.length = 4 :=
  earClipI_complete (by decide) (by decide)

/-- An eight-vertex star: simple and counterclockwise, so ear clipping returns six triangles. -/
def star8I : List IPoint :=
  [⟨4, 0⟩, ⟨5, 3⟩, ⟨8, 4⟩, ⟨5, 5⟩, ⟨4, 8⟩, ⟨3, 5⟩, ⟨0, 4⟩, ⟨3, 3⟩]

example : ∃ ts, earClipI star8I = some ts ∧ ts.length = 6 :=
  earClipI_complete (by decide) (by decide)

/-- The comb, by the theorem rather than by evaluation. -/
example : ∃ ts, earClipI combI = some ts ∧ ts.length = combI.length - 2 :=
  earClipI_complete (by decide) (by decide)

/-- The clockwise L is simple, and `earClipI` fails on it, as it must. -/
example : ¬ ∃ ts, earClipI ellCWI = some ts := by
  rw [earClipI_isSome_iff (by decide)]
  decide

/-- Degenerate input: four collinear points are not simple, so no guarantee applies (and none is
claimed); `earClipI` indeed fails. -/
example : isSimpleI [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] = false ∧
    earClipI [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] = none := by decide

/-- Too few vertices: not simple. -/
example : isSimpleI [⟨0, 0⟩, ⟨1, 0⟩] = false := by decide

end ComputationalGeometry.Examples.ExactComplete
