import LeanComputationalGeometry.ExactSort
import Mathlib.Data.Finset.Card

/-!
# A greedy algorithm: stabbing intervals with the fewest points

Given closed intervals `[l, r]` of integers, find a smallest set of points meeting all of them.
The greedy algorithm sorts the intervals by right end and scans them, choosing the right end of
every interval that the last chosen point misses (`stabPass`, `greedyStab`).

* `stabPass_stabs`: every interval contains a chosen point (soundness);
* `stabPass_disjoint`: the intervals whose right ends were chosen are pairwise disjoint;
* `greedyStab_optimal`: hence every set of points meeting all intervals has at least as many
  points as the greedy choice (optimality, by the disjoint witnesses).

An interval is an integer point `⟨l, r⟩` with `l` its left end and `r` its right end; an interval
with `r < l` is empty and is met by no point, so the soundness theorem assumes `l ≤ r` for every
interval. The scan is linear; the sort is `msortI` on the swapped pairs `⟨r, l⟩`.
-/

namespace ComputationalGeometry

/-- `x` lies in the interval `I = [I.x, I.y]`. -/
def InIv (x : ℤ) (I : IPoint) : Prop := I.x ≤ x ∧ x ≤ I.y

/-- Scan intervals sorted by right end, with the last chosen point `c`: the chosen intervals. -/
def stabPass : List IPoint → Option ℤ → List IPoint
  | [], _ => []
  | I :: rest, some c => if I.x ≤ c then stabPass rest (some c) else I :: stabPass rest (some I.y)
  | I :: rest, none => I :: stabPass rest (some I.y)

/-- Swap the two coordinates. -/
def swapI (p : IPoint) : IPoint := ⟨p.y, p.x⟩

/-- The intervals sorted by right end. -/
def sortByRight (Is : List IPoint) : List IPoint := (msortI (Is.map swapI)).map swapI

/-- The greedy choice of stabbing points: the right ends of the chosen intervals. -/
def greedyStab (Is : List IPoint) : List ℤ := (stabPass (sortByRight Is) none).map (·.y)

/-- Sorted by right end. -/
def SortedR (Is : List IPoint) : Prop := Is.Pairwise fun I J => I.y ≤ J.y

theorem sortedR_sortByRight (Is : List IPoint) : SortedR (sortByRight Is) := by
  unfold SortedR sortByRight
  rw [List.pairwise_map]
  refine (pairwise_msortI _).imp fun {a b} h => ?_
  simp only [swapI]
  simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem mem_sortByRight (Is : List IPoint) (I : IPoint) : I ∈ sortByRight Is ↔ I ∈ Is := by
  unfold sortByRight
  rw [List.mem_map]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp ((msortI_perm _).mem_iff.mp hJ)
    simpa [swapI] using hK
  · intro hI
    exact ⟨swapI I, (msortI_perm _).mem_iff.mpr (List.mem_map_of_mem hI), by simp [swapI]⟩

theorem stabPass_sub : ∀ (Is : List IPoint) (c : Option ℤ), ∀ J ∈ stabPass Is c, J ∈ Is
  | [], _, J, hJ => by simp [stabPass] at hJ
  | I :: rest, some c, J, hJ => by
    simp only [stabPass] at hJ
    split_ifs at hJ
    · exact List.mem_cons_of_mem _ (stabPass_sub rest _ J hJ)
    · rcases List.mem_cons.mp hJ with rfl | hJ
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (stabPass_sub rest _ J hJ)
  | I :: rest, none, J, hJ => by
    simp only [stabPass] at hJ
    rcases List.mem_cons.mp hJ with rfl | hJ
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (stabPass_sub rest _ J hJ)

/-- **Soundness.** On intervals sorted by right end, with the last chosen point `c` no larger
than any right end still to come, every interval meets the last chosen point or a newly chosen
right end. -/
theorem stabPass_stabs : ∀ (Is : List IPoint) (c : Option ℤ), SortedR Is →
    (∀ I ∈ Is, I.x ≤ I.y) → (∀ c₀, c = some c₀ → ∀ I ∈ Is, c₀ ≤ I.y) →
    ∀ I ∈ Is, (∃ c₀, c = some c₀ ∧ InIv c₀ I) ∨ ∃ J ∈ stabPass Is c, InIv J.y I
  | [], _, _, _, _, I, hI => absurd hI (List.not_mem_nil)
  | I :: rest, c, hs, hne, hc, K, hK => by
    obtain ⟨hI, hrest⟩ := List.pairwise_cons.mp hs
    -- the scan continues with `c'`, which is at most every later right end
    have step : ∀ c', (∀ c₀, c' = some c₀ → ∀ J ∈ rest, c₀ ≤ J.y) →
        ∀ K ∈ rest, (∃ c₀, c' = some c₀ ∧ InIv c₀ K) ∨ ∃ J ∈ stabPass rest c', InIv J.y K :=
      fun c' hc' => stabPass_stabs rest c' hrest (fun J hJ => hne J (List.mem_cons_of_mem _ hJ))
        hc'
    cases c with
    | none =>
      simp only [stabPass]
      have hc' : ∀ c₀, some I.y = some c₀ → ∀ J ∈ rest, c₀ ≤ J.y := by
        intro c₀ h J hJ; cases h; exact hI J hJ
      rcases List.mem_cons.mp hK with rfl | hK
      · exact Or.inr ⟨K, List.mem_cons_self .., hne K (List.mem_cons_self ..), le_rfl⟩
      · rcases step _ hc' K hK with ⟨c₀, h, hin⟩ | ⟨J, hJ, hin⟩
        · cases h; exact Or.inr ⟨I, List.mem_cons_self .., hin⟩
        · exact Or.inr ⟨J, List.mem_cons_of_mem _ hJ, hin⟩
    | some c =>
      simp only [stabPass]
      split_ifs with hx
      · rcases List.mem_cons.mp hK with rfl | hK
        · exact Or.inl ⟨c, rfl, hx, hc c rfl K (List.mem_cons_self ..)⟩
        · have hc' : ∀ c₀, some c = some c₀ → ∀ J ∈ rest, c₀ ≤ J.y := by
            intro c₀ h J hJ; cases h; exact hc c rfl J (List.mem_cons_of_mem _ hJ)
          exact step _ hc' K hK
      · have hc' : ∀ c₀, some I.y = some c₀ → ∀ J ∈ rest, c₀ ≤ J.y := by
          intro c₀ h J hJ; cases h; exact hI J hJ
        rcases List.mem_cons.mp hK with rfl | hK
        · exact Or.inr ⟨K, List.mem_cons_self .., hne K (List.mem_cons_self ..), le_rfl⟩
        · rcases step _ hc' K hK with ⟨c₀, h, hin⟩ | ⟨J, hJ, hin⟩
          · cases h; exact Or.inr ⟨I, List.mem_cons_self .., hin⟩
          · exact Or.inr ⟨J, List.mem_cons_of_mem _ hJ, hin⟩

/-- The chosen intervals all start after the last chosen point, and are pairwise disjoint: each
starts after the previous one ends. -/
theorem stabPass_disjoint : ∀ (Is : List IPoint) (c : Option ℤ), SortedR Is →
    (∀ c₀, c = some c₀ → ∀ I ∈ Is, c₀ ≤ I.y) →
    (∀ c₀, c = some c₀ → ∀ J ∈ stabPass Is c, c₀ < J.x) ∧
      (stabPass Is c).Pairwise fun I J => I.y < J.x
  | [], _, _, _ => ⟨by simp [stabPass], by simp [stabPass]⟩
  | I :: rest, c, hs, hc => by
    obtain ⟨hI, hrest⟩ := List.pairwise_cons.mp hs
    have hcI : ∀ c₀, some I.y = some c₀ → ∀ J ∈ rest, c₀ ≤ J.y := by
      intro c₀ h J hJ; cases h; exact hI J hJ
    cases c with
    | none =>
      simp only [stabPass]
      obtain ⟨h1, h2⟩ := stabPass_disjoint rest (some I.y) hrest hcI
      exact ⟨by simp, List.Pairwise.cons (fun J hJ => h1 I.y rfl J hJ) h2⟩
    | some c =>
      simp only [stabPass]
      have hcle : c ≤ I.y := hc c rfl I (List.mem_cons_self ..)
      split_ifs with hx
      · exact stabPass_disjoint rest (some c) hrest
          (fun c₀ h J hJ => hc c₀ h J (List.mem_cons_of_mem _ hJ))
      · obtain ⟨h1, h2⟩ := stabPass_disjoint rest (some I.y) hrest hcI
        refine ⟨fun c₀ h J hJ => ?_, List.Pairwise.cons (fun J hJ => h1 I.y rfl J hJ) h2⟩
        cases h
        rcases List.mem_cons.mp hJ with rfl | hJ
        · omega
        · have := h1 I.y rfl J hJ
          omega

/-- **Soundness of the greedy choice.** -/
theorem greedyStab_stabs (Is : List IPoint) (hne : ∀ I ∈ Is, I.x ≤ I.y) :
    ∀ I ∈ Is, ∃ x ∈ greedyStab Is, InIv x I := by
  intro I hI
  have := stabPass_stabs (sortByRight Is) none (sortedR_sortByRight Is)
    (fun J hJ => hne J ((mem_sortByRight Is J).mp hJ)) (by simp) I ((mem_sortByRight Is I).mpr hI)
  rcases this with ⟨c₀, h, -⟩ | ⟨J, hJ, hin⟩
  · cases h
  · exact ⟨J.y, List.mem_map_of_mem hJ, hin⟩

/-- **Optimality of the greedy choice.** Every finite set of points meeting all intervals has
at least as many points as the greedy choice. -/
theorem greedyStab_optimal (Is : List IPoint) (Q : Finset ℤ) (hQ : ∀ I ∈ Is, ∃ x ∈ Q, InIv x I) :
    (greedyStab Is).length ≤ Q.card := by
  set C := stabPass (sortByRight Is) none with hC
  have hdisj : C.Pairwise fun I J => I.y < J.x :=
    (stabPass_disjoint (sortByRight Is) none (sortedR_sortByRight Is) (by simp)).2
  have hsub : ∀ J ∈ C, J ∈ Is := fun J hJ => (mem_sortByRight Is J).mp (stabPass_sub _ _ J hJ)
  -- choose a point of `Q` in each chosen interval; disjointness makes the choice injective
  classical
  let f : Fin C.length → ℤ := fun i => Classical.choose (hQ C[i] (hsub _ (List.getElem_mem _)))
  have hf : ∀ i, f i ∈ Q ∧ InIv (f i) C[i] := fun i =>
    Classical.choose_spec (hQ C[i] (hsub _ (List.getElem_mem _)))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hd : C[i].y < C[j].x := List.pairwise_iff_getElem.mp hdisj i j i.isLt j.isLt hlt
      have h1 := (hf i).2; have h2 := (hf j).2
      unfold InIv at h1 h2; rw [hij] at h1; omega
    · have hd : C[j].y < C[i].x := List.pairwise_iff_getElem.mp hdisj j i j.isLt i.isLt hlt
      have h1 := (hf i).2; have h2 := (hf j).2
      unfold InIv at h1 h2; rw [hij] at h1; omega
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := Q) (fun i _ => (hf i).1)
    (fun i _ j _ h => hinj h)
  rw [Finset.card_univ, Fintype.card_fin] at this
  have hl : (greedyStab Is).length = C.length := by simp [greedyStab, C]
  rw [hl]; exact this

end ComputationalGeometry
