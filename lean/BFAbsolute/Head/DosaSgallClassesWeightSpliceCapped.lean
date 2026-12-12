import BFAbsolute.Head.DosaSgallClassesWeightSplice

/-! Capped regular baselines for the two nonterminal cases. The baseline
uses only the bonus floor, so a buried huge bonus remains available. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private noncomputable def floorBonus (b : Fin (bins I π)) : ℝ :=
  ∑ j ∈ receipts I π b.val I.n, bonusFloor (I.size (π j))

/-- The baseline is independent of the designation of either exceptional
label; it is the scaled load plus the bonus floors of its receipts. -/
noncomputable def floorBinWeight (b : Fin (bins I π)) : ℝ :=
  (6 / 5) * bfLoad I π b + floorBonus b

theorem floorBinWeight_eq (b : Fin (bins I π)) :
    floorBinWeight b = (6 / 5) * bfLoad I π b +
      ∑ j ∈ receipts I π b.val I.n, bonusFloor (I.size (π j)) := rfl

private noncomputable def floorEdge {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π)) (i : Fin n) : ℝ :=
  (6 / 5) * bfLoad I π (C i.castSucc) + floorBonus (C i.succ)

private theorem floorEdge_pay {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)}
    (ht : D2Trace I π C ∅) (i : Fin n) (hl : 2 / 3 ≤ bfLoad I π (C i.castSucc)) :
    1 ≤ floorEdge C i := by
  have hij : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  obtain ⟨c, d, he⟩ := ht.ordered_edges _ _ hij
  obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
  have hu' := (Finset.mem_sdiff.mp hu).1
  have hv' := (Finset.mem_sdiff.mp hv).1
  simpa only [floorEdge, floorBonus, Finset.sdiff_empty] using
    amortize_successor (fun j => I.size (π j)) (fun j => bonusFloor (I.size (π j)))
      (bfLoad I π (C i.castSucc)) (receipts I π (C i.succ).val I.n) ∅ u v huv
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu').1, Finset.notMem_empty _⟩)
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv').1, Finset.notMem_empty _⟩)
      hl (by linarith only [(d1_medium_refusal he hu').2])
      (by linarith only [(d1_medium_refusal he hv').2]) (fun _ _ => le_rfl)

private theorem floorWeight_eq {n : ℕ} (hc : s.regularBins.card = n + 1) :
    (∑ b ∈ s.regularBins, floorBinWeight (I := I) (π := π) b) =
      (6 / 5) * bfLoad I π (s.regularChain hc (Fin.last n)) +
      (∑ i : Fin n, floorEdge (s.regularChain hc).toEmbedding i) + floorBonus (s.regularChain hc 0) := by
  rw [← s.regularChain_map_univ hc, Finset.sum_map]
  let C := (s.regularChain hc).toEmbedding
  change (∑ i : Fin (n + 1), ((6 / 5) * bfLoad I π (C i) + floorBonus (C i))) =
    (6 / 5) * bfLoad I π (C (Fin.last n)) + (∑ i : Fin n, floorEdge C i) + floorBonus (C 0)
  unfold floorEdge
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (6 / 5 : ℝ) * bfLoad I π (C i)),
    Fin.sum_univ_succ (fun i : Fin (n + 1) => floorBonus (C i))]
  ring

private theorem floorBonus_nonneg (b : Fin (bins I π)) : 0 ≤ floorBonus b :=
  Finset.sum_nonneg fun j _ => bonusFloor_nonneg (I.size (π j))

/-- The regular all-large case pays its common baseline without using any
ordinary huge surplus. -/
theorem capped_common_regular_all_large (h : s.AdjacentClassPairs) (hF : s.freakyBins = ∅)
    (hl : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight (I := I) (π := π) b := by
  have hcommon : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  rw [hcommon]
  cases hc : s.regularBins.card with
  | zero => rw [Finset.card_eq_zero.mp hc]; norm_num
  | succ n =>
    have ht := s.d2Trace_empty h hc
    have he : (n : ℝ) ≤ ∑ i : Fin n, floorEdge (s.regularChain hc).toEmbedding i := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => floorEdge_pay ht i (hl _ (s.regularChain_mem hc _)))
    rw [s.floorWeight_eq hc, Nat.cast_add, Nat.cast_one]
    linarith only [he, hl _ (s.regularChain_mem hc (Fin.last n)), floorBonus_nonneg (s.regularChain hc 0)]

private theorem floorBonus_paid_later {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)}
    (ht : D2Trace I π C ∅) (k i : Fin n) (hi : k.castSucc < i.succ)
    {x : ℝ} (hx : 0 < x) (hl : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    1 / 5 ≤ floorBonus (C i.succ) := by
  classical
  obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
  have hu' := (Finset.mem_sdiff.mp hu).1
  have hv' := (Finset.mem_sdiff.mp hv).1
  have hs := (case2_later_geometry ht k hi hx hl).2.2
  have hbonus (a : Fin I.n) (ha : a ∈ d1Medium I π (C i.succ)) :
      1 / 10 ≤ bonusFloor (I.size (π a)) := by
    unfold bonusFloor
    rw [min_eq_left (by linarith only [hs a ha, hx])]
    exact le_max_right _ _
  have hsub : {u, v} ⊆ receipts I π (C i.succ).val I.n := by
    simp [Finset.insert_subset_iff, (Finset.mem_filter.mp hu').1, (Finset.mem_filter.mp hv').1]
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => bonusFloor (I.size (π j)))
    hsub (fun j _ _ => bonusFloor_nonneg _)
  rw [Finset.sum_pair huv] at he
  change _ ≤ floorBonus (C i.succ) at he
  linarith only [he, hbonus u hu', hbonus v hv']

/-- The regular light-internal case also needs only capped bonuses. -/
theorem capped_common_regular_light_internal (h : s.AdjacentClassPairs) (hF : s.freakyBins = ∅)
    {n : ℕ} (hc : s.regularBins.card = n + 1) (k : Fin n)
    (hl : bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight (I := I) (π := π) b := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let x := (2 / 3 : ℝ) - bfLoad I π (C k.castSucc)
  have hx : 0 < x := sub_pos.mpr hl
  have heq : bfLoad I π (C k.castSucc) = 2 / 3 - x := by simp [x]
  have ht : D2Trace I π C ∅ := s.d2Trace_empty h hc
  have hpay (i : Fin n) : 1 ≤ floorEdge C i + if i = k then (6 / 5) * x else 0 := by
    by_cases he : i = k
    · subst i
      have hbonus := floorBonus_paid_later ht k k (by change k.val < k.val + 1; omega) hx heq
      simp only [floorEdge, heq, if_true]
      linarith only [hbonus]
    · have hi : i.castSucc ≠ k.castSucc := fun h' =>
        he (Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h'))
      have hl' : 2 / 3 ≤ bfLoad I π (C i.castSucc) := by
        rcases lt_or_gt_of_ne hi with hbefore | hafter
        · obtain ⟨a, b, he⟩ := ht.ordered_edges _ _ hbefore
          have hm := d1_prior_load_from_light he (x := x / 2) (by linarith only [heq])
          linarith only [hm, hx]
        · linarith only [(case2_later_geometry ht k hafter hx heq).1, hx]
      simpa only [if_neg he, add_zero] using floorEdge_pay ht i hl'
  have he : (n : ℝ) ≤ (∑ i : Fin n, floorEdge C i) + (6 / 5) * x := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => hpay i)
  have hlast := (case2_later_geometry ht k (show k.castSucc < Fin.last n from k.isLt) hx heq).1
  have hcommon : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  rw [hcommon, s.floorWeight_eq hc, hc, Nat.cast_add, Nat.cast_one]
  change _ ≤ (6 / 5) * bfLoad I π (C (Fin.last n)) + (∑ i : Fin n, floorEdge C i) + floorBonus (C 0)
  linarith only [he, hlast, hx, floorBonus_nonneg (C 0)]

end BFAbsolute.DosaSgall.ClassSelection
