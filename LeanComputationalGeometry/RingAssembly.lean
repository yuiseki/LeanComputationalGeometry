import LeanComputationalGeometry.Polygon.SignedArea
import LeanComputationalGeometry.Polygon.Winding
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Joining directed edges into rings

The last step of an overlay: the pieces that stay are directed edges, and they have to be joined into rings.

* `card_leave_eq_card_enter`: going once around a point through sectors that are inside or outside, one
  leaves the inside as often as one enters it. This is why **at every point as many boundary edges arrive
  as depart**.
* `exists_next_edge`: when that is so, every edge can be given a next edge that starts where it ends, each
  edge being the next of exactly one.
* `exists_rings`: **so the edges can be joined into rings, using each edge exactly once**; every sum over the
  edges is the sum over the rings. In particular the winding numbers (`exists_rings_windingNumber`) and the
  areas (`exists_rings_signedArea2`) add up to the right values.

The rings may touch or cross themselves, and there are several ways to join the edges at a point where more
than two meet. For the condition at a point of a region's boundary see `Sectors.lean`.
-/

namespace ComputationalGeometry

open Finset Function

/-- **Around a point one leaves the inside as often as one enters it.** -/
theorem card_leave_eq_card_enter {n : ℕ} (inside : Fin n → Prop) [DecidablePred inside] :
    #{i | inside i ∧ ¬inside (finRotate n i)} = #{i | ¬inside i ∧ inside (finRotate n i)} := by
  have h : ∑ i, (if inside (finRotate n i) then 1 else 0) = ∑ i, if inside i then 1 else 0 :=
    Equiv.sum_comp (finRotate n) fun i => if inside i then 1 else 0
  have h2 : #{i | inside i ∧ ¬inside (finRotate n i)} + ∑ i, (if inside (finRotate n i) then 1 else 0) =
      #{i | ¬inside i ∧ inside (finRotate n i)} + ∑ i, if inside i then 1 else 0 := by
    rw [card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize finRotate n i = j
    by_cases h1 : inside i <;> by_cases h2 : inside j <;> simp [h1, h2]
  omega

section Edges

variable {E V : Type*} [Fintype E] [DecidableEq V] {src tgt : E → V}

/-- **When as many edges arrive as depart at every point, each edge has a next one.** -/
theorem exists_next_edge (h : ∀ v, #{e | tgt e = v} = #{e | src e = v}) :
    ∃ σ : Equiv.Perm E, ∀ e, src (σ e) = tgt e := by
  have hc : ∀ v, Fintype.card {e // tgt e = v} = Fintype.card {e // src e = v} := fun v => by
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  let τ := Equiv.sigmaCongrRight fun v => Fintype.equivOfCardEq (hc v)
  exact ⟨((Equiv.sigmaFiberEquiv tgt).symm.trans τ).trans (Equiv.sigmaFiberEquiv src),
    fun e => (Fintype.equivOfCardEq (hc (tgt e)) ⟨e, rfl⟩).2⟩

/-- The condition is also necessary. -/
theorem card_eq_of_next_edge (σ : Equiv.Perm E) (h : ∀ e, src (σ e) = tgt e) (v : V) :
    #{e | tgt e = v} = #{e | src e = v} := by
  refine card_bij (fun e _ => σ e) (fun e he => ?_) (fun _ _ _ _ h => σ.injective h) fun e he => ?_
  · simpa [h] using he
  · exact ⟨σ.symm e, by simpa [← h] using he, by simp⟩

/-- Following the next edge splits the edges into closed walks, each edge used once. -/
theorem exists_orbits [DecidableEq E] (σ : Equiv.Perm E) (S : Finset E) (hS : ∀ e ∈ S, σ e ∈ S) :
    ∃ L : List E, ∀ (M : Type*) [AddCommMonoid M] (g : E → M),
      ∑ e ∈ S, g e = (L.map fun e => ∑ i ∈ range (minimalPeriod σ e), g (σ^[i] e)).sum := by
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨[], fun M _ g => by simp⟩
    have hper : 0 < minimalPeriod σ e :=
      minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts e)
    set O := (range (minimalPeriod σ e)).image fun i => σ^[i] e with hO
    have hmem : ∀ x, x ∈ O ↔ ∃ k, σ^[k] e = x := fun x => by
      rw [hO, mem_image]
      exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k % minimalPeriod σ e,
        mem_range.mpr (Nat.mod_lt _ hper), by rw [iterate_mod_minimalPeriod_eq, h]⟩⟩
    have hOS : O ⊆ S := fun x hx => by
      obtain ⟨k, rfl⟩ := (hmem x).mp hx
      clear hx
      induction k with
      | zero => exact he
      | succ k ihk => rw [iterate_succ_apply']; exact hS _ ihk
    have heO : e ∈ O := (hmem e).mpr ⟨0, rfl⟩
    have hinv : ∀ x ∈ S \ O, σ x ∈ S \ O := fun x hx => by
      rw [mem_sdiff] at hx ⊢
      refine ⟨hS x hx.1, fun h => hx.2 ?_⟩
      obtain ⟨k, hk⟩ := (hmem _).mp h
      refine (hmem x).mpr ⟨k + (minimalPeriod σ e - 1), σ.injective ?_⟩
      rw [← hk, ← iterate_succ_apply' σ,
        show (k + (minimalPeriod σ e - 1)).succ = k + minimalPeriod σ e by omega, iterate_add_apply,
        iterate_minimalPeriod]
    have hlt : #(S \ O) < n := hn ▸ card_lt_card
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h he)).2 heO⟩
    obtain ⟨L, hL⟩ := ih _ hlt (S \ O) hinv rfl
    refine ⟨e :: L, fun M _ g => ?_⟩
    rw [List.map_cons, List.sum_cons, ← hL, ← sum_sdiff hOS, add_comm, hO, sum_image]
    intro i hi j hj hij
    exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij

end Edges

section Rings

variable {E : Type*} [Fintype E] {src tgt : E → Point2D}

/-- The ring of the starting points met when following the next edge from `e`. -/
noncomputable def orbitRing (src : E → Point2D) (σ : Equiv.Perm E) (e : E) : RawPolygon :=
  ⟨minimalPeriod σ e, fun i => src (σ^[i] e)⟩

theorem val_finRotate {n : ℕ} (i : Fin n) : ((finRotate n i : Fin n) : ℕ) = (i + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n => simp [finRotate_apply, Fin.val_add]

omit [Fintype E] in
theorem sum_orbitRing {M : Type*} [AddCommMonoid M] {σ : Equiv.Perm E} (h : ∀ e, src (σ e) = tgt e)
    (f : Point2D → Point2D → M) (e : E) :
    ∑ i, f ((orbitRing src σ e).vertex i) ((orbitRing src σ e).vertex ((orbitRing src σ e).next i)) =
      ∑ i ∈ range (minimalPeriod σ e), f (src (σ^[i] e)) (tgt (σ^[i] e)) := by
  rw [← Fin.sum_univ_eq_sum_range fun i => f (src (σ^[i] e)) (tgt (σ^[i] e))]
  refine sum_congr rfl fun i _ => ?_
  have hv := val_finRotate (n := minimalPeriod σ e) i
  change f (src (σ^[i] e)) (src (σ^[(finRotate (minimalPeriod σ e) i : Fin _)] e)) = _
  rw [hv, iterate_mod_minimalPeriod_eq, iterate_succ_apply', h]

variable (h : ∀ v, #{e | tgt e = v} = #{e | src e = v})
include h

/-- **The edges can be joined into rings, using each edge exactly once**: every sum over the edges is the
sum over the rings. -/
theorem exists_rings : ∃ Ps : List RawPolygon, ∀ (M : Type*) [AddCommMonoid M] (f : Point2D → Point2D → M),
    ∑ e, f (src e) (tgt e) = (Ps.map fun P => ∑ i, f (P.vertex i) (P.vertex (P.next i))).sum := by
  classical
  obtain ⟨σ, hσ⟩ := exists_next_edge h
  obtain ⟨L, hL⟩ := exists_orbits σ univ fun _ _ => mem_univ _
  refine ⟨L.map (orbitRing src σ), fun M _ f => ?_⟩
  rw [hL M fun e => f (src e) (tgt e), List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ => (sum_orbitRing hσ f e).symm)

/-- **The winding numbers of the rings add up to that of the edges.** -/
theorem exists_rings_windingNumber : ∃ Ps : List RawPolygon, ∀ p,
    ∑ e, edgeContribution p (src e) (tgt e) = (Ps.map fun P => P.windingNumber p).sum := by
  obtain ⟨Ps, hPs⟩ := exists_rings h
  exact ⟨Ps, fun p => hPs ℤ (edgeContribution p)⟩

/-- **So do the areas.** -/
theorem exists_rings_signedArea2 : ∃ Ps : List RawPolygon,
    ∑ e, cross (src e) (tgt e) = (Ps.map fun P => P.signedArea2).sum := by
  obtain ⟨Ps, hPs⟩ := exists_rings h
  exact ⟨Ps, hPs ℝ cross⟩

end Rings

end ComputationalGeometry
