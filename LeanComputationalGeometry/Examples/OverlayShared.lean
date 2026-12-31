import LeanComputationalGeometry.OverlayShared
import LeanComputationalGeometry.ExactEarClip

/-!
# Examples: two areas with a common border

The square `[0, 2] × [0, 2]` and its neighbour `[2, 4] × [-1, 3]`. Their sides on the line `x = 2` have
different lengths and are travelled in opposite directions. The point `(2, 1)` of the common part leaves
the boundary when the areas are united, and their intersection has no area there.
-/

namespace ComputationalGeometry.Examples

open Point2D Set

/-- The square `[0, 2] × [0, 2]`. -/
def westArea : List IPoint := [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]

/-- The rectangle `[2, 4] × [-1, 3]`. -/
def eastArea : List IPoint := [⟨2, -1⟩, ⟨4, -1⟩, ⟨4, 3⟩, ⟨2, 3⟩]

theorem westArea_isSimple : (toRawPolygon westArea).IsSimple := (isSimpleI_iff _).mpr (by decide)

theorem eastArea_isSimple : (toRawPolygon eastArea).IsSimple := (isSimpleI_iff _).mpr (by decide)

theorem westArea_isCCW : (toRawPolygon westArea).IsCCW := by
  rw [RawPolygon.IsCCW, signedArea2_toRawPolygon]
  exact_mod_cast (by decide : 0 < signedArea2I westArea)

theorem eastArea_isCCW : (toRawPolygon eastArea).IsCCW := by
  rw [RawPolygon.IsCCW, signedArea2_toRawPolygon]
  exact_mod_cast (by decide : 0 < signedArea2I eastArea)

theorem common_border :
    mk 2 1 ∉ frontier ((toRawPolygon westArea).region ∪ (toRawPolygon eastArea).region) ∧
      mk 2 1 ∉ closure (interior ((toRawPolygon westArea).region ∩ (toRawPolygon eastArea).region)) := by
  have a0 : (toRawPolygon westArea).vertex (1 : Fin 4) = mk ((2 : ℤ) : ℝ) ((0 : ℤ) : ℝ) := rfl
  have a1 : (toRawPolygon westArea).vertex ((toRawPolygon westArea).next (1 : Fin 4)) =
    mk ((2 : ℤ) : ℝ) ((2 : ℤ) : ℝ) := rfl
  have b0 : (toRawPolygon eastArea).vertex (3 : Fin 4) = mk ((2 : ℤ) : ℝ) ((3 : ℤ) : ℝ) := rfl
  have b1 : (toRawPolygon eastArea).vertex ((toRawPolygon eastArea).next (3 : Fin 4)) =
    mk ((2 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) := rfl
  have h := RawPolygon.shared_opposite westArea_isSimple westArea_isCCW eastArea_isSimple eastArea_isCCW
    (i := (1 : Fin 4)) (j := (3 : Fin 4)) (p := mk 2 1)
    (by rw [a0, a1]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩)
    (by rw [b0, b1]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩)
    (by rw [a0, a1, b0]; norm_num [orient_def]) (by rw [a0, a1, b1]; norm_num [orient_def])
    (by rw [a0, a1, b0, b1]; norm_num [dot])
  exact ⟨h.1, h.2.2.2⟩

end ComputationalGeometry.Examples
