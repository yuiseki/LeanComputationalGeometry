import LeanComputationalGeometry.BufferArc
import LeanComputationalGeometry.Overlay
import LeanComputationalGeometry.RingAssembly

/-!
# At every point the boundary arrives as often as it departs

Let the boundary of a region, near a point `v`, lie on finitely many rays from `v`. Between two
neighbouring rays there is a sector, and each sector is inside or outside as a whole.

* `sector_subset_or_disjoint`: that every sector is entirely inside or entirely outside.
* `card_depart_eq_card_arrive`: direct each ray that separates inside from outside so that the inside is on
  its left. **Then as many rays depart from `v` as arrive at it.** This is the condition under which
  `exists_rings` joins the edges into rings.
-/

namespace ComputationalGeometry

open Point2D Set Real

variable {n : ℕ} (θ : Fin n → ℝ)

/-- The direction of the next ray, one turn later after the last one. -/
noncomputable def nextAngle (j : Fin n) : ℝ :=
  if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ ⟨0, j.pos⟩ + 2 * π

/-- The points nearer than `ε` to `v` strictly between the ray `j` and the next. -/
def sector (v : Point2D) (ε : ℝ) (j : Fin n) : Set Point2D :=
  (fun x : ℝ × ℝ => v + polar x.1 x.2) '' (Ioo 0 ε ×ˢ Ioo (θ j) (nextAngle θ j))

/-- The ray `j`, up to the distance `ε`. -/
def rayPiece (v : Point2D) (ε : ℝ) (j : Fin n) : Set Point2D :=
  (fun ρ : ℝ => v + polar ρ (θ j)) '' Ioo 0 ε

variable {θ}

theorem isPreconnected_sector (v : Point2D) (ε : ℝ) (j : Fin n) : IsPreconnected (sector θ v ε j) := by
  refine (((convex_Ioo 0 ε).prod (convex_Ioo _ _)).isPreconnected).image _ (Continuous.continuousOn ?_)
  have e : (fun x : ℝ × ℝ => v + polar x.1 x.2) =
      fun x => v + ((x.1 * cos x.2) • mk 1 0 + (x.1 * sin x.2) • mk 0 1) := by
    funext x
    congr 1
    apply Point2D.ext <;> simp [polar]
  rw [e]; fun_prop

theorem polar_inj {ρ ρ' s t : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : polar ρ s = polar ρ' t) :
    ρ = ρ' ∧ ∃ m : ℤ, s = t + m * (2 * π) := by
  have h1 : ρ = ρ' := by rw [← dist_polar_zero hρ.le s, h, dist_polar_zero hρ'.le]
  subst h1
  have hx := congrArg Point2D.x h
  have hy := congrArg Point2D.y h
  simp only [polar, x_mk, y_mk] at hx hy
  have hc : cos (s - t) = 1 := by
    rw [cos_sub, mul_left_cancel₀ hρ.ne' hx, mul_left_cancel₀ hρ.ne' hy]
    linear_combination sin_sq_add_cos_sq t
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hc
  exact ⟨rfl, m, by linarith⟩

variable (hθ : StrictMono θ) (hturn : ∀ i j, θ i < θ j + 2 * π)
include hθ hturn

/-- No ray runs through a sector. -/
theorem disjoint_sector_rayPiece (v : Point2D) (ε : ℝ) (j k : Fin n) :
    Disjoint (sector θ v ε j) (rayPiece θ v ε k) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩ ⟨ρ', hρ', h⟩
  obtain ⟨-, m, hm⟩ := polar_inj hρ'.1 hρ.1 (add_left_cancel h)
  have hpi := pi_pos
  have h0 : θ ⟨0, j.pos⟩ ≤ θ j := hθ.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have h0k : θ ⟨0, j.pos⟩ ≤ θ k := hθ.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have hk := hturn k ⟨0, j.pos⟩
  have ht1 : θ j < t := ht.1
  have ht2 : t < nextAngle θ j := ht.2
  have hn : nextAngle θ j ≤ θ ⟨0, j.pos⟩ + 2 * π := by
    unfold nextAngle; split_ifs
    · exact (hturn _ _).le
    · exact le_rfl
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by nlinarith
    have h2 : (m : ℝ) < 1 := by nlinarith
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  subst hm0
  have hkt : θ k = t := by simpa using hm
  rw [← hkt] at ht1 ht2
  have hjk : (j : ℕ) < k := hθ.lt_iff_lt.mp ht1
  unfold nextAngle at ht2
  split_ifs at ht2 with hj
  · have := Fin.lt_def.mp (hθ.lt_iff_lt.mp ht2)
    simp only at this
    omega
  · have := k.isLt
    omega

variable {R : Set Point2D} {v : Point2D} {ε : ℝ}
  (hR : ∀ p ∈ frontier R, p ≠ v → dist p v < ε → ∃ k, p ∈ rayPiece θ v ε k)
include hR

/-- **Every sector is entirely inside or entirely outside.** -/
theorem sector_subset_or_disjoint (j : Fin n) : sector θ v ε j ⊆ R ∨ Disjoint (sector θ v ε j) R := by
  refine subset_or_disjoint_of_frontier (isPreconnected_sector v ε j) (disjoint_left.mpr fun p hp hf => ?_)
  have hp' := hp
  obtain ⟨⟨ρ, t⟩, ⟨hρ, -⟩, rfl⟩ := hp'
  have hd : dist (v + polar ρ t) v = ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_zero_right, dist_polar_zero hρ.1.le]
  obtain ⟨k, hk⟩ := hR _ hf (fun h => by
    rw [show v + polar ρ t = v from h, dist_self] at hd
    exact hρ.1.ne hd) (hd.trans_lt hρ.2)
  exact disjoint_left.mp (disjoint_sector_rayPiece hθ hturn v ε j k) hp hk

omit hR in
theorem sector_nonempty (hε : 0 < ε) (j : Fin n) : (sector θ v ε j).Nonempty := by
  have h : θ j < nextAngle θ j := by
    unfold nextAngle; split_ifs with hj
    · exact hθ (Fin.lt_def.mpr (Nat.lt_succ_self _))
    · exact hturn _ _
  exact ((nonempty_Ioo.mpr hε).prod (nonempty_Ioo.mpr h)).image _

open Finset Classical in
/-- **As many boundary rays depart from `v` as arrive at it.** The ray after the sector `i` has this sector on
its right and the next sector on its left. The rays with the inside only on the left depart, those with the
inside only on the right arrive. -/
theorem card_depart_eq_card_arrive (hε : 0 < ε) :
    #{i : Fin n | Disjoint (sector θ v ε i) R ∧ sector θ v ε (finRotate n i) ⊆ R} =
      #{i : Fin n | sector θ v ε i ⊆ R ∧ Disjoint (sector θ v ε (finRotate n i)) R} := by
  have hd : ∀ i, Disjoint (sector θ v ε i) R ↔ ¬sector θ v ε i ⊆ R := fun i => by
    obtain ⟨x, hx⟩ := sector_nonempty (v := v) hθ hturn hε i
    exact ⟨fun h hs => Set.disjoint_left.mp h hx (hs hx),
      (sector_subset_or_disjoint hθ hturn hR i).resolve_left⟩
  simp only [hd]
  exact (card_leave_eq_card_enter fun i => sector θ v ε i ⊆ R).symm

end ComputationalGeometry
