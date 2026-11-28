import LeanComputationalGeometry.Delaunay

/-!
# Brute-force Delaunay triangles, worked, with the degenerate cases

- five points in general position: four triangles, a triangulation of the hull (checked here by
  inspection, not by a theorem);
- four cocircular points (a square): all four triangles have empty circles and overlap; both
  triangulations along a diagonal pass `checkDelaunayI`, so the Delaunay triangulation is not
  unique and the brute-force output is not a triangulation;
- a repeated site: the triangle appears once per copy;
- collinear sites: no triangle.
-/

namespace ComputationalGeometry.Examples.Delaunay

open ComputationalGeometry

example : delaunayBruteI [⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 3⟩, ⟨0, 4⟩, ⟨2, 1⟩] =
    [(0, 1, 4), (0, 4, 3), (1, 2, 4), (2, 3, 4)] := by decide

def square : List IPoint := [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]

example : delaunayBruteI square = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] := by decide
example : checkDelaunayI square [(0, 1, 2), (0, 2, 3)] = true := by decide
example : checkDelaunayI square [(0, 1, 3), (1, 2, 3)] = true := by decide

example : delaunayBruteI [⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩] = [(0, 2, 3), (1, 2, 3)] := by decide

example : delaunayBruteI [⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩] = [] := by decide

end ComputationalGeometry.Examples.Delaunay
