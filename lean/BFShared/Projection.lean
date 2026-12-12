import BFShared.Mean
import Mathlib.Data.List.NodupEquivFin

/-! Counting a fixed label projection without conditioning on an algorithmic cut. -/

namespace BFShared

/-- The relative order of the labels of a fixed stock. The actual BF run is not projected. -/
def project (I : Instance) (S : Finset (Label I)) (π : Order I) : List (Label I) :=
  (word I π).filter (fun i => decide (i ∈ S))

theorem project_nodup (I : Instance) (S : Finset (Label I)) (π : Order I) :
    (project I S π).Nodup :=
  (List.nodup_ofFn_ofInjective π.injective).filter _

theorem mem_project (I : Instance) (S : Finset (Label I)) (π : Order I) (i : Label I) :
    i ∈ project I S π ↔ i ∈ S := by
  have hi : i ∈ word I π := List.mem_ofFn.mpr ⟨π.symm i, π.apply_symm_apply i⟩
  simp [project, hi]

private theorem project_trans_subtype (I : Instance) (S : Finset (Label I)) (π : Order I)
    (σ : Equiv.Perm (↥S)) :
    project I S (π.trans (Equiv.Perm.ofSubtype σ)) = (project I S π).map (Equiv.Perm.ofSubtype σ) := by
  have hw : word I (π.trans (Equiv.Perm.ofSubtype σ)) = (word I π).map (Equiv.Perm.ofSubtype σ) := by
    simp only [word, List.map_ofFn]
    rfl
  rw [project, hw, List.filter_map, project]
  congr 2
  funext i
  simp only [Function.comp_apply]
  have h := Equiv.Perm.ofSubtype_apply_mem_iff_mem σ i
  by_cases hi : i ∈ S
  · simp [hi, h.mpr hi]
  · have hf : (Equiv.Perm.ofSubtype σ) i ∉ S := fun h' => hi (h.mp h')
    simp [hi, hf]

private theorem enumerations_match {α : Type*} [DecidableEq α] (S : Finset α)
    (u v : List α) (hu : u.Nodup) (hv : v.Nodup)
    (mu : ∀ i, i ∈ u ↔ i ∈ S) (mv : ∀ i, i ∈ v ↔ i ∈ S) :
    ∃ σ : Equiv.Perm (↥S), u.map (Equiv.Perm.ofSubtype σ) = v := by
  let eu : Fin u.length ≃ ↥S := (List.Nodup.getEquiv u hu).trans (Equiv.subtypeEquivRight mu)
  let ev : Fin v.length ≃ ↥S := (List.Nodup.getEquiv v hv).trans (Equiv.subtypeEquivRight mv)
  have hlen : u.length = v.length := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr eu).trans (Fintype.card_congr ev).symm
  let σ := eu.symm.trans ((finCongr hlen).trans ev)
  refine ⟨σ, List.ext_getElem (by simpa using hlen) ?_⟩
  intro i hi hj
  have hi' : i < u.length := by simpa using hi
  let j : Fin u.length := ⟨i, hi'⟩
  have he : σ (eu j) = ev ((finCongr hlen) j) := by simp [σ]
  have hh : (Equiv.Perm.ofSubtype σ : α → α) (eu j).val = (ev ((finCongr hlen) j)).val := by
    rw [Equiv.Perm.ofSubtype_apply_coe, he]
  simp only [List.getElem_map]
  exact hh

/-- SH-PROJ. Every enumeration of `S` has exactly `n! / S.card!` label-permutation lifts. -/
theorem project_fiber_card (I : Instance) (S : Finset (Label I)) (w : List (Label I))
    (hw : w.Nodup) (hm : ∀ i, i ∈ w ↔ i ∈ S) :
    Fintype.card {π : Order I // project I S π = w} = I.n.factorial / S.card.factorial := by
  classical
  let F := {π : Order I // project I S π = w}
  let act : Equiv.Perm (↥S) × F → Order I := fun p => p.2.val.trans (Equiv.Perm.ofSubtype p.1)
  have hinj : Function.Injective act := by
    rintro ⟨σ, u⟩ ⟨τ, v⟩ he
    change u.val.trans (Equiv.Perm.ofSubtype σ) = v.val.trans (Equiv.Perm.ofSubtype τ) at he
    have hp : w.map (Equiv.Perm.ofSubtype σ) = w.map (Equiv.Perm.ofSubtype τ) := by
      simpa only [project_trans_subtype, u.property, v.property] using congrArg (project I S) he
    have hστ : σ = τ := by
      apply Equiv.ext
      intro a
      apply Subtype.ext
      simpa only [Equiv.Perm.ofSubtype_apply_coe] using (List.map_inj_left.mp hp) a.val ((hm a).mpr a.property)
    subst τ
    suffices h : u = v by rw [h]
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact (Equiv.Perm.ofSubtype σ).injective (Equiv.congr_fun he j)
  have hsurj : Function.Surjective act := by
    intro π
    obtain ⟨σ, hs⟩ := enumerations_match S (project I S π) w (project_nodup I S π) hw (mem_project I S π) hm
    have ht : project I S (π.trans (Equiv.Perm.ofSubtype σ)) = w := (project_trans_subtype I S π σ).trans hs
    refine ⟨(σ.symm, ⟨_, ht⟩), ?_⟩
    have hσ : (Equiv.Perm.ofSubtype σ.symm : Equiv.Perm (Label I)) = (Equiv.Perm.ofSubtype σ).symm :=
      map_inv Equiv.Perm.ofSubtype σ
    apply Equiv.ext
    intro j
    change (Equiv.Perm.ofSubtype σ.symm : Equiv.Perm (Label I)) ((Equiv.Perm.ofSubtype σ) (π j)) = π j
    rw [hσ, Equiv.symm_apply_apply]
  have hc := Fintype.card_congr (Equiv.ofBijective act ⟨hinj, hsurj⟩)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_coe, perm_card I] at hc
  change Fintype.card F = _
  rw [← hc, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

end BFShared
