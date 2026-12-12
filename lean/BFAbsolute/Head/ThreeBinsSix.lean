import BFAbsolute.Head.ThreeBins

/-! The six-label branch of EXT-3, including transport back to full orders. -/

namespace BFAbsolute.ThreeBins

open BFShared
open scoped BigOperators

noncomputable section

/-- The fixed stock of labels whose size is strictly above one third. -/
def nonSmall (I : Instance) : Finset (Label I) := by
  classical
  exact Finset.univ.filter (fun i => (1 : ℝ) / 3 < I.size i)

@[simp] theorem mem_nonSmall (I : Instance) (i : Label I) :
    i ∈ nonSmall I ↔ (1 : ℝ) / 3 < I.size i := by
  classical
  simp [nonSmall]

/-- Each feasible row contains at most two non-small items. -/
theorem nonSmall_card_le_six (I : Instance) (hpack : Feasible I 3) : (nonSmall I).card ≤ 6 := by
  classical
  obtain ⟨f, hf⟩ := hpack
  let row (j : Fin 3) := (nonSmall I).filter (fun i => f i = j)
  have hrow (j : Fin 3) : (row j).card ≤ 2 := by
    by_contra! h
    have hsub : row j ⊆ Finset.univ.filter (fun i => f i = j) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub (fun i _ _ => (I.size_pos i).le)
    have hu : (∑ i ∈ row j, I.size i) ≤ 1 := hs.trans (hf j)
    have hl : (∑ _ ∈ row j, (1 : ℝ) / 3) < ∑ i ∈ row j, I.size i :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
        (fun i hi => (mem_nonSmall I i).mp (Finset.mem_filter.mp hi).1)
    rw [Finset.sum_const, nsmul_eq_mul] at hl
    have hc : (3 : ℝ) ≤ (row j).card := by exact_mod_cast (show 3 ≤ (row j).card by omega)
    linarith only [hu, hl, hc]
  have hs : ∑ j : Fin 3, (row j).card = (nonSmall I).card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, row] using
      (Finset.sum_fiberwise (nonSmall I) f (fun _ => (1 : ℕ)))
  have hb : (∑ j : Fin 3, (row j).card) ≤ ∑ _ : Fin 3, 2 := Finset.sum_le_sum (fun j _ => hrow j)
  rw [hs] at hb
  simpa using hb

private def listToStock {α : Type} [DecidableEq α] (S : Finset α) {k : ℕ} (hk : S.card = k)
    (l : List α) (huniq : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ∈ S) : Fin k ≃ ↥S := by
  let e := (List.Nodup.getEquiv l huniq).trans (Equiv.subtypeEquivRight hmem)
  have hlen : l.length = k := by
    simpa only [Fintype.card_fin, Fintype.card_coe, hk] using Fintype.card_congr e
  exact (finCongr hlen.symm).trans e

private theorem listToStock_val {α : Type} [DecidableEq α] (S : Finset α) {k : ℕ} (hk : S.card = k)
    (l : List α) (huniq : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ∈ S) (i : Fin k) :
    ((listToStock S hk l huniq hmem i : S) : α) = l[i.val]'(by
      have he := Fintype.card_congr ((List.Nodup.getEquiv l huniq).trans (Equiv.subtypeEquivRight hmem))
      simp only [Fintype.card_fin, Fintype.card_coe, hk] at he
      omega) := rfl

private def sortedList (I : Instance) : List (Label I) := by
  classical
  exact (nonSmall I).toList.mergeSort (fun a b => decide (I.size a ≤ I.size b))

private theorem sortedList_perm (I : Instance) : List.Perm (sortedList I) (nonSmall I).toList :=
  List.mergeSort_perm _ _

private theorem sortedList_size (I : Instance) :
    (sortedList I).Pairwise (fun a b => I.size a ≤ I.size b) := by
  classical
  unfold sortedList
  simpa only [decide_eq_true_eq] using
    (List.sorted_mergeSort (le := fun a b : Label I => decide (I.size a ≤ I.size b))
      (fun a b c => by simpa only [decide_eq_true_eq] using (le_trans :
        I.size a ≤ I.size b → I.size b ≤ I.size c → I.size a ≤ I.size c))
      (fun a b => by simp [le_total]) (nonSmall I).toList)

private def sortedStock (I : Instance) (h : (nonSmall I).card = 6) : Fin 6 ≃ ↥(nonSmall I) :=
  listToStock _ h (sortedList I) ((sortedList_perm I).nodup_iff.mpr (Finset.nodup_toList _))
    (fun _ => (sortedList_perm I).mem_iff.trans Finset.mem_toList)

private theorem sortedStock_mono (I : Instance) (h : (nonSmall I).card = 6) :
    Monotone (fun i => I.size (sortedStock I h i).val) := by
  intro a b hab
  rcases lt_or_eq_of_le hab with hlt | rfl
  · dsimp only [sortedStock]
    rw [listToStock_val, listToStock_val]
    exact List.pairwise_iff_getElem.mp (sortedList_size I) _ _ _ _ hlt
  · exact le_rfl

private def arrivalFinset (I : Instance) (π : Order I) : Finset (Fin I.n) :=
  (nonSmall I).map π.symm.toEmbedding

private theorem mem_arrivalFinset (I : Instance) (π : Order I) (i : Fin I.n) :
    i ∈ arrivalFinset I π ↔ π i ∈ nonSmall I := by simp [arrivalFinset]

private def arrivalList (I : Instance) (π : Order I) : List (Fin I.n) :=
  (List.finRange I.n).filter (fun i => decide (i ∈ arrivalFinset I π))

private theorem mem_arrivalList (I : Instance) (π : Order I) (i : Fin I.n) :
    i ∈ arrivalList I π ↔ i ∈ arrivalFinset I π := by simp [arrivalList]

private def arrivalPositions (I : Instance) (h : (nonSmall I).card = 6) (π : Order I) :
    Fin 6 ≃ ↥(arrivalFinset I π) :=
  listToStock _ ((Finset.card_map _).trans h) (arrivalList I π)
    ((List.nodup_finRange I.n).filter _) (mem_arrivalList I π)

private theorem arrivalPositions_mono (I : Instance) (h : (nonSmall I).card = 6) (π : Order I) :
    StrictMono (fun i => (arrivalPositions I h π i).val) := by
  intro a b hab
  dsimp only [arrivalPositions]
  rw [listToStock_val, listToStock_val]
  exact List.pairwise_iff_getElem.mp ((List.pairwise_lt_finRange I.n).filter _) _ _ _ _ hab

private def arrivalStock (I : Instance) (h : (nonSmall I).card = 6) (π : Order I) :
    Fin 6 ≃ ↥(nonSmall I) :=
  (arrivalPositions I h π).trans (π.subtypeEquiv (mem_arrivalFinset I π))

private def rankOrder (I : Instance) (h : (nonSmall I).card = 6) (π : Order I) : Equiv.Perm (Fin 6) :=
  (arrivalStock I h π).trans (sortedStock I h).symm

private def projectionWord (I : Instance) (h : (nonSmall I).card = 6) (σ : Equiv.Perm (Fin 6)) :
    List (Label I) := List.ofFn (fun i => (sortedStock I h (σ i)).val)

private theorem projectionWord_nodup (I : Instance) (h : (nonSmall I).card = 6) (σ : Equiv.Perm (Fin 6)) :
    (projectionWord I h σ).Nodup :=
  List.nodup_ofFn_ofInjective (Subtype.val_injective.comp ((sortedStock I h).injective.comp σ.injective))

private theorem mem_projectionWord (I : Instance) (h : (nonSmall I).card = 6) (σ : Equiv.Perm (Fin 6))
    (a : Label I) : a ∈ projectionWord I h σ ↔ a ∈ nonSmall I := by
  rw [projectionWord, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (sortedStock I h (σ i)).property
  · intro ha
    obtain ⟨i, hi⟩ := ((σ.trans (sortedStock I h)).surjective ⟨a, ha⟩)
    exact ⟨i, congrArg Subtype.val hi⟩

private theorem projectionWord_injective (I : Instance) (h : (nonSmall I).card = 6) :
    Function.Injective (projectionWord I h) := by
  intro a b he
  apply Equiv.ext
  intro i
  have hn (σ : Equiv.Perm (Fin 6)) : i.val < (projectionWord I h σ).length := by simp [projectionWord]
  have hh : (projectionWord I h a)[i.val]'(hn a) = (projectionWord I h b)[i.val]'(hn b) := by
    congr
  simp only [projectionWord, List.getElem_ofFn] at hh
  exact (sortedStock I h).injective (Subtype.ext hh)

private theorem project_eq_projectionWord (I : Instance) (h : (nonSmall I).card = 6) (π : Order I) :
    project I (nonSmall I) π = projectionWord I h (rankOrder I h π) := by
  have hw : word I π = (List.finRange I.n).map π := by
    rw [word, List.finRange, List.map_ofFn]
    rfl
  have he : project I (nonSmall I) π = (arrivalList I π).map π := by
    rw [project, hw, List.filter_map, arrivalList]
    simp only [mem_arrivalFinset]
    rfl
  rw [he]
  have hl : (arrivalList I π).length = 6 := by
    have hh := Fintype.card_congr ((List.Nodup.getEquiv (arrivalList I π) ((List.nodup_finRange I.n).filter _)).trans
      (Equiv.subtypeEquivRight (mem_arrivalList I π)))
    simpa only [Fintype.card_fin, Fintype.card_coe, arrivalFinset, Finset.card_map, h] using hh
  apply List.ext_getElem (by simp [projectionWord, hl])
  intro n hn hm
  simp only [projectionWord, List.getElem_ofFn, List.getElem_map, rankOrder, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  unfold arrivalStock arrivalPositions
  simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  have hn' : n < (arrivalList I π).length := by simpa only [List.length_map] using hn
  change π ((arrivalList I π)[n]'hn') = π _
  rw [listToStock_val]

private theorem rank_fiber_card (I : Instance) (h : (nonSmall I).card = 6) (σ : Equiv.Perm (Fin 6)) :
    (Finset.univ.filter (fun π : Order I => rankOrder I h π = σ)).card = I.n.factorial / 720 := by
  classical
  have he (π : Order I) : rankOrder I h π = σ ↔ project I (nonSmall I) π = projectionWord I h σ := by
    rw [project_eq_projectionWord I h π]
    exact ⟨congrArg (projectionWord I h), fun e => projectionWord_injective I h e⟩
  have hc := Fintype.card_congr (Equiv.subtypeEquivRight he)
  rw [Fintype.card_subtype, project_fiber_card I (nonSmall I) _
    (projectionWord_nodup I h σ) (mem_projectionWord I h σ), h] at hc
  exact hc

private theorem actual_order_is_good (I : Instance) (hpack : Feasible I 3)
    (h : (nonSmall I).card = 6) (π : Order I) (hg : SixGood (rankOrder I h π)) : bins I π ≤ 4 := by
  let a : Fin 6 ↪ Label I := (sortedStock I h).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let p : Fin 6 ↪ Fin I.n := (arrivalPositions I h π).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine bins_le_four_of_six_good I π hpack a p (rankOrder I h π)
    (fun i => (mem_nonSmall I _).mp (sortedStock I h i).property)
    (sortedStock_mono I h) (arrivalPositions_mono I h π) ?_ ?_ hg
  · intro i
    change π (arrivalPositions I h π i).val = (sortedStock I h (rankOrder I h π i)).val
    simp only [rankOrder, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · intro j hj
    have hm : j ∈ arrivalFinset I π := (mem_arrivalFinset I π j).mpr ((mem_nonSmall I _).mpr hj)
    obtain ⟨i, hi⟩ := (arrivalPositions I h π).surjective ⟨j, hm⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- A set of actual full labelled orders of density exactly one fifth, all
    using at most four bins. No order of the small items is constrained. -/
theorem exists_good_orders_of_six (I : Instance) (hpack : Feasible I 3) (h : (nonSmall I).card = 6) :
    ∃ G : Finset (Order I), 5 * G.card = Fintype.card (Order I) ∧ ∀ π ∈ G, bins I π ≤ 4 := by
  classical
  let T := Finset.univ.filter SixGood
  let G := Finset.univ.filter (fun π : Order I => SixGood (rankOrder I h π))
  let m := I.n.factorial / 720
  have hg : G.card = 144 * m := by
    have he := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Order I)) T (rankOrder I h)
    have hfilter : (Finset.univ.filter (fun π => rankOrder I h π ∈ T)) = G := by
      ext π
      simp [T, G]
    rw [hfilter] at he
    calc
      G.card = ∑ σ ∈ T, (Finset.univ.filter (fun π => rankOrder I h π = σ)).card := he.symm
      _ = ∑ _ ∈ T, m := Finset.sum_congr rfl (fun σ _ => rank_fiber_card I h σ)
      _ = 144 * m := by rw [Finset.sum_const, Nat.nsmul_eq_mul, show T.card = 144 from six_good_card]
  have ha : Fintype.card (Order I) = 720 * m := by
    have he := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Order I))
      (Finset.univ : Finset (Equiv.Perm (Fin 6))) (rankOrder I h)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at he
    calc
      _ = ∑ σ : Equiv.Perm (Fin 6), (Finset.univ.filter (fun π => rankOrder I h π = σ)).card := he.symm
      _ = ∑ _ : Equiv.Perm (Fin 6), m := Finset.sum_congr rfl (fun σ _ => rank_fiber_card I h σ)
      _ = 720 * m := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rfl
  refine ⟨G, ?_, fun π hπ => actual_order_is_good I hpack h π (Finset.mem_filter.mp hπ).2⟩
  rw [hg, ha, ← Nat.mul_assoc]

/-- The approved bound for the six-non-small-label branch of EXT-3. -/
theorem expectedBins_le_of_six (I : Instance) (hpack : Feasible I 3) (h : (nonSmall I).card = 6) :
    expectedBins I ≤ (24 / 5 : ℝ) := by
  obtain ⟨G, hG, hgood⟩ := exists_good_orders_of_six I hpack h
  exact expectedBins_le_of_good_count I (volume_le_of_feasible I hpack) G hgood hG.ge

/-- The remaining EXT-3 input is precisely the at-most-five-label estimate. -/
theorem threeBins_of_at_most_five
    (hsmall : ∀ I : Instance, opt I = 3 → (nonSmall I).card ≤ 5 → expectedBins I ≤ (24 / 5 : ℝ)) :
    ∀ I : Instance, opt I = 3 → expectedBins I ≤ (24 / 5 : ℝ) := by
  intro I ho
  have hp := (opt_spec I).2.1
  rw [ho] at hp
  have hc := nonSmall_card_le_six I hp
  by_cases h : (nonSmall I).card = 6
  · exact expectedBins_le_of_six I hp h
  · exact hsmall I ho (by omega)

end
end BFAbsolute.ThreeBins
