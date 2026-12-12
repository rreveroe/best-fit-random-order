import BFAsymptotic.TemplateSlots

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

set_option maxHeartbeats 900000 in
/-- Fill a maximal prefix of same-type slots in each class, then assign
one singleton to each unmet labelled item. The overflow sum is exact
for this assignment, including classes with zero slots. -/
theorem restricted_cost_of_template_counts (J : Instance) (W : Finset (Label J))
    {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {b : ℕ} (T : TemplateSlots S b)
    (kind : Label J → A) (skind : S → A)
    (hfit : ∀ a s, kind a = skind s → J.size a ≤ T.size s ∧
      countWeight (J.size a) ≤ countWeight (T.size s)) :
    restrictedCost J W ≤ b+(∑ i : A, ((W.filter (fun a => kind a = i)).card-
      (Finset.univ.filter (fun s => skind s = i)).card)) := by
  let D (i : A) := W.filter (fun a => kind a = i)
  let Y (i : A) := Finset.univ.filter (fun s => skind s = i)
  let k (i : A) := min (D i).card (Y i).card
  let M := Σ i : A, Fin (k i)
  let item (i : A) (j : Fin (k i)) := ((D i).equivFin.symm (Fin.castLE (min_le_left ..) j))
  let dest (i : A) (j : Fin (k i)) := ((Y i).equivFin.symm (Fin.castLE (min_le_right ..) j))
  have hi (i : A) (j : Fin (k i)) : (item i j).val ∈ W ∧ kind (item i j).val = i :=
    (Finset.mem_filter.mp (item i j).property)
  have hd (i : A) (j : Fin (k i)) : skind (dest i j).val = i := (Finset.mem_filter.mp (dest i j).property).2
  let I : M ↪ Label J := ⟨fun ij => (item ij.1 ij.2).val,by
    rintro ⟨i,j⟩ ⟨p,q⟩ h
    have he : i = p := (hi i j).2.symm.trans ((congrArg kind h).trans (hi p q).2)
    subst p
    apply congrArg (Sigma.mk i)
    exact Fin.ext (congrArg (fun z : Fin (D i).card => z.val) ((D i).equivFin.symm.injective (Subtype.ext h)))⟩
  let E : M ↪ S := ⟨fun ij => (dest ij.1 ij.2).val,by
    rintro ⟨i,j⟩ ⟨p,q⟩ h
    have he : i = p := (hd i j).symm.trans ((congrArg skind h).trans (hd p q))
    subst p
    apply congrArg (Sigma.mk i)
    exact Fin.ext (congrArg (fun z : Fin (Y i).card => z.val) ((Y i).equivFin.symm.injective (Subtype.ext h)))⟩
  let G := Finset.univ.map I
  have hG : G ⊆ W := by
    intro a ha
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp ha
    exact (hi i j).1
  let r (ij : M) : ↥G := ⟨I ij,Finset.mem_map.mpr ⟨ij,Finset.mem_univ _,rfl⟩⟩
  have hr : Function.Bijective r := by
    refine ⟨fun i j h => I.injective (congrArg Subtype.val h),?_⟩
    intro s
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp s.property
    exact ⟨i,Subtype.ext he⟩
  let eq := Equiv.ofBijective r hr
  let e := eq.symm.toEmbedding.trans E
  have he (i : ↥G) : J.size i.val ≤ T.size (e i) ∧ countWeight (J.size i.val) ≤ countWeight (T.size (e i)) := by
    obtain ⟨⟨j,k⟩,rfl⟩ := eq.surjective i
    have h : kind (item j k).val = skind (dest j k).val := (hi j k).2.trans (hd j k).symm
    simpa only [e,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,eq.symm_apply_apply] using hfit _ _ h
  have hcost := (restricted_cost_spec J W).2 _ (restricted_from_slots J W G hG T e (fun i => (he i).1) (fun i => (he i).2))
  have hCard : G.card = ∑ i : A, k i := by simp [G,M,Fintype.card_sigma]
  have hn : (∑ i : A, (D i).card) = W.card := by
    have H := Finset.sum_card_fiberwise_eq_card_filter W (Finset.univ : Finset A) kind
    simpa [D] using H
  have hδ (i : A) : (D i).card-(Y i).card+k i = (D i).card := by
    unfold k; omega
  have hsum : (∑ i : A, ((D i).card-(Y i).card))+(∑ i, k i) = W.card := by
    rw [← Finset.sum_add_distrib]
    simp only [hδ,hn]
  have hdiff := Finset.card_sdiff_add_card_eq_card hG
  have hdiff' : (W\G).card = ∑ i, ((D i).card-(Y i).card) := by omega
  exact hcost.trans_eq (congrArg (fun x : ℕ => b+x) hdiff')

end
end BFAsymptotic
