import BFAbsolute.Head.DosaSgallParityAuditLight
import BFAbsolute.Head.DosaSgallResidueH
import BFAbsolute.Head.DosaSgallClassesWeightSpliceD3

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private noncomputable def e3Retained (E : Finset (Fin I.n)) (B : Fin (bins I π)) : ℝ :=
  (6/5) * bfLoad I π B + retainedBonus I π s.d0 s.f1 E B

private theorem e3_bonus_nonneg (a : Fin I.n) : 0 ≤ modifiedBonus I.size s.d0 s.f1 (π a) :=
  (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π a)).le)

private theorem e3_weight_sum (E : Finset (Fin I.n)) :
    (∑ B : Fin (bins I π), s.e3Retained E B) =
      (∑ a : Label I, itemWeight I.size s.d0 s.f1 a) -
        ∑ a ∈ E, modifiedBonus I.size s.d0 s.f1 (π a) := by
  classical
  let M (a : Fin I.n) := modifiedBonus I.size s.d0 s.f1 (π a)
  let T (B : Fin (bins I π)) := E.filter (fun a => finalDest I π a = B)
  have hLocal (B : Fin (bins I π)) : s.e3Retained E B + (∑ a ∈ T B, M a) = bfWeight I π s.d0 s.f1 B := by
    let R := receipts I π B.val I.n
    have hSub : T B ⊆ R := fun a ha => mem_receipts.mpr
      ⟨a.isLt, (congrArg Fin.val (Finset.mem_filter.mp ha).2).symm⟩
    have hd : R \ T B = R \ E := by
      ext a
      simp only [T, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨hR,hNot⟩ => ⟨hR,fun hE => hNot ⟨hE,Fin.ext (mem_receipts.mp hR).2.symm⟩⟩,
        fun ⟨hR,hNot⟩ => ⟨hR,fun hT => hNot hT.1⟩⟩
    have hs := Finset.sum_sdiff (f := M) hSub
    rw [hd] at hs
    rw [s.bin_weight_eq_scaled_bonus]
    unfold e3Retained retainedBonus
    change (_ + ∑ a ∈ R \ E, M a) + (∑ a ∈ T B, M a) = _ + ∑ a ∈ R, M a
    linarith only [hs]
  have hFiber : (∑ B : Fin (bins I π), ∑ a ∈ T B, M a) = ∑ a ∈ E, M a := by
    exact Finset.sum_fiberwise E (finalDest I π) M
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (bins I π)))) rfl (fun b _ => hLocal b)
  rw [Finset.sum_add_distrib,hFiber,sum_bfWeight] at hSum
  exact eq_sub_of_add_eq hSum

private theorem e3_h_opener_bonus {B : Fin (bins I π)} (hB : B ∈ s.hBins)
    (E : Finset (Fin I.n)) (hE : ∀ a ∈ E, ¬ IsHItem I.size s.d0 s.f1 (π a)) :
    modifiedBonus I.size s.d0 s.f1 (π (binOpener I π B)) ≤ retainedBonus I π s.d0 s.f1 E B := by
  have hh := s.hBins_opener_isH hB
  exact Finset.single_le_sum (fun a _ => s.e3_bonus_nonneg a)
    (Finset.mem_sdiff.mpr ⟨binOpener_mem I π B, fun he => hE _ he hh⟩)

private theorem e3_h_retained (hCount : 3 ≤ s.hBins.card) (E : Finset (Fin I.n))
    (hE : ∀ a ∈ E, ¬ IsHItem I.size s.d0 s.f1 (π a)) :
    (s.hBins.card : ℝ) < ∑ B ∈ s.hBins, s.e3Retained E B := by
  classical
  have hLarge (B : Fin (bins I π)) (hB : B ∈ s.hBins)
      (hn : s.d0 ≠ some (π (binOpener I π B))) :
      1/2 < I.size (π (binOpener I π B)) ∧ 2/5 ≤ retainedBonus I π s.d0 s.f1 E B := by
    rcases s.hBins_opener_isH hB with hd | ⟨hh,hf⟩
    · exact (hn hd).elim
    · have hp := s.e3_h_opener_bonus hB E hE
      rw [modifiedBonus, if_neg hn, if_neg hf, if_pos hh] at hp
      exact ⟨hh,hp⟩
  cases hD : s.d0 with
  | none =>
    have hPay (B : Fin (bins I π)) (hB : B ∈ s.hBins) : 1 < s.e3Retained E B := by
      obtain ⟨hHuge,hPay⟩ := hLarge B hB (by simp [hD])
      have hLoad := bfLoad_ge_receipt (I := I) (π := π) (binOpener_mem I π B)
      unfold e3Retained
      linarith only [hHuge,hLoad,hPay]
    obtain ⟨B,hB⟩ := Finset.card_pos.mp (by omega : 0 < s.hBins.card)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_lt_sum (fun B hB => (hPay B hB).le) ⟨B,hB,hPay B hB⟩
  | some z =>
    obtain ⟨D,t,hD',ht,rfl⟩ := s.hBins_contains_d0 hD
    let Δ := (1/2 : ℝ) - I.size (π t)
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht.2
    have hOp : binOpener I π D = t := by
      have hh := binOpener_mem I π D
      simpa only [ht.1,Finset.mem_singleton] using hh
    have hMine : 1-(9/5)*Δ ≤ s.e3Retained E D := by
      have hBonus := s.e3_h_opener_bonus hD' E hE
      rw [hOp, modifiedBonus, if_pos hD] at hBonus
      have hLoad := bfLoad_singleton I π D t ht.1
      unfold e3Retained
      dsimp [Δ]
      linarith only [hBonus,hLoad]
    have hOther (B : Fin (bins I π)) (hB : B ∈ s.hBins.erase D) : 1+(6/5)*Δ < s.e3Retained E B := by
      obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
      have hn : s.d0 ≠ some (π (binOpener I π B)) := by
        intro he
        have hEq := π.injective (Option.some.inj (he.symm.trans hD))
        have hm := binOpener_mem I π B
        rw [hEq] at hm
        have hmt : t ∈ receipts I π D.val I.n := by rw [ht.1]; simp
        exact hne (Fin.ext ((mem_receipts.mp hm).2.trans (mem_receipts.mp hmt).2.symm))
      have hPay := (hLarge B hB hn).2
      have hLoad := other_bfLoad_of_singleton I π D B t ht.1 hne
      unfold e3Retained
      dsimp [Δ]
      linarith only [hPay,hLoad]
    have hN := Finset.card_erase_add_one hD'
    have hN' : ((s.hBins.erase D).card : ℝ) + 1 = s.hBins.card := by exact_mod_cast hN
    have h2 : (2 : ℝ) ≤ (s.hBins.erase D).card := by exact_mod_cast (show 2 ≤ (s.hBins.erase D).card by omega)
    obtain ⟨B,hB⟩ := Finset.card_pos.mp (by omega : 0 < (s.hBins.erase D).card)
    have hPay := Finset.sum_lt_sum (fun B hB => (hOther B hB).le) ⟨B,hB,hOther B hB⟩
    simp only [Finset.sum_const,nsmul_eq_mul] at hPay
    have hSum := Finset.sum_erase_add s.hBins (s.e3Retained E) hD'
    have hh := mul_le_mul_of_nonneg_right h2 hΔ
    nlinarith only [hPay,hSum,hMine,hN',hh,hΔ]

private theorem e3_big_retained (E : Finset (Fin I.n)) :
    (s.bigBins.card : ℝ) ≤ ∑ B ∈ s.bigBins, s.e3Retained E B := by
  have hh := Finset.sum_le_sum (s := s.bigBins) (f := fun _ => (1 : ℝ)) (g := s.e3Retained E) (by
    intro B hB
    have hLoad := ((s.mem_bigBins B).mp hB).2.2
    have hB : 0 ≤ retainedBonus I π s.d0 s.f1 E B := Finset.sum_nonneg fun a _ => s.e3_bonus_nonneg a
    unfold e3Retained
    linarith only [hLoad,hB])
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hh

/-- Every reserved label is charged exactly once, even if its BF bin is
outside the regular chain. Big bins use their scaled load; H bins retain
their counted opener. -/
theorem e3_cap_of_paid_reserve {n : ℕ} (hc : s.regularBins.card = n+1)
    (hf : s.freakyBins = ∅) (hH : 3 ≤ s.hBins.card) (E : Finset (Fin I.n))
    (hNoH : ∀ a ∈ E, ¬ IsHItem I.size s.d0 s.f1 (π a))
    (hCharge : (n : ℝ)+1-1/5 ≤ d2RegularWeight (s.regularChain hc).toEmbedding E s.d0 s.f1)
    (hUpper : (∑ t : Label I, itemWeight I.size s.d0 s.f1 t) ≤
      (17/10 : ℝ)*opt I - 1/10 + ∑ a ∈ E, modifiedBonus I.size s.d0 s.f1 (π a)) :
    bins I π ≤ (17*opt I)/10 := by
  classical
  have hCommon : s.regularBins = s.commonBins := by simpa [hf] using s.regular_freaky_union
  have hC := s.classBins_card
  rw [← hCommon,hc] at hC
  have hCard : (s.hBins.card : ℝ) + s.bigBins.card + ((n : ℝ)+1) = bins I π := by exact_mod_cast hC
  have hSum : (∑ b ∈ s.hBins, s.e3Retained E b) + (∑ b ∈ s.bigBins, s.e3Retained E b) +
      (∑ b ∈ s.regularBins, s.e3Retained E b) = ∑ b, s.e3Retained E b := by
    rw [hCommon, ← Finset.sum_union s.hBins_big_disjoint, ← Finset.sum_union s.hBins_big_common_disjoint, s.classBins_union]
  rw [s.e3_weight_sum] at hSum
  have hR : (n : ℝ)+1-1/5 ≤ ∑ b ∈ s.regularBins, s.e3Retained E b := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
    exact hCharge
  have hLo := add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (s.e3_h_retained hH E hNoH) (s.e3_big_retained E)) hR
  rw [hSum] at hLo
  apply cap_of_regular_exception_row (bins I π) (opt I) _ _ _ hUpper
  linarith only [hCard,hLo]

private theorem e3_rank4_subset_empty {n : ℕ} (C : Fin (n+1) ↪ Fin (bins I π)) (E : Finset (Fin I.n)) :
    d2Rank4 C E none ⊆ d2Rank4 C ∅ none := by
  classical
  intro i hi
  obtain ⟨_, hel,hr⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hel.1,by simp,by simp [d2FreakyGap]⟩,hr⟩

/-- Proposition 4.11(i) on the actual regular residue chain for any reserve
of size at most two that genuinely leaves two non-small items per successor.
No claim is made for the colliding-row reserve, which uses different charges. -/
theorem e3_paid_retained_bound {n : ℕ} (hc : s.regularBins.card = n+1)
    (hN : s.NormalizedClassTrace) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I)
    (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7) (hρ : opt I + 1 < 2*(n+1))
    (hRes : 10 * bins I π = 17 * opt I + 1)
    (E : Finset (Fin I.n)) (hE : E.card ≤ 2)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding E) :
    (n : ℝ)+1-1/5 ≤ d2RegularWeight (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
  classical
  let C := (s.regularChain hc).toEmbedding
  by_cases hLast : bfLoad I π (C (Fin.last n)) < 2/3
  · have hHalf : 1/2 ≤ bfLoad I π (C (Fin.last n)) :=
      (s.common_load_gt_half_of_violation hN (by omega)
        (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))).le
    let x := (2/3 - bfLoad I π (C (Fin.last n)))/2
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hLight : bfLoad I π (C (Fin.last n)) = 2/3 - 2*x := by dsimp [x]; ring
    have hAlpha : 8 ≤ d2Alpha C E none := by
      by_cases h17 : opt I = 17
      · have h4 := s.parity_opt17_rank_four_bound hc hN.classPairs hf h17 (by omega) hH hx hHalf hLight
        have h4' : (d2Rank4 C E none).card ≤ 4 := (Finset.card_le_card (e3_rank4_subset_empty C E)).trans h4
        by_contra! hlow
        have hEligible : n ≤ (d2Rank23 C E none).card + (d2Rank4 C E none).card + 3 :=
          d2_eligible_count ht none hE
        have h5 := d2_low_alpha_many_rank_four C E none (by omega) hlow
        omega
      · exact (d2_alpha_count ht none hE).2.1 (by omega)
    exact (d2_actual_thresholds ht none s.d0 s.f1 hx hHalf hLight).2 hAlpha
  · by_cases hInner : ∃ j : Fin n, bfLoad I π (C j.castSucc) < 2/3
    · obtain ⟨j,hj⟩ := hInner
      have h := s.regular_retained_weight_light_internal hc ht j hj
      rw [hc, Nat.cast_add, Nat.cast_one] at h
      exact h.le
    · have h := s.regular_retained_weight_all_large hc ht (by
        intro B hB
        obtain ⟨j,rfl⟩ := s.regularChain_index hc hB
        induction j using Fin.lastCases with
        | last => exact le_of_not_gt hLast
        | cast j => exact le_of_not_gt (fun h => hInner ⟨j,h⟩))
      rw [hc, Nat.cast_add, Nat.cast_one] at h
      exact h

set_option maxHeartbeats 1100000 in
/-- E.1 for an actual unhit row. Only later rank-three bins need the
opening-triple information; all other eligibility follows by cardinality. -/
theorem e3_cap_of_unhit_row {n : ℕ} (hc : s.regularBins.card = n+1)
    (hN : s.NormalizedClassTrace) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I)
    (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7) (hρ : opt I + 1 < 2*(n+1))
    (hRes : 10 * bins I π = 17 * opt I + 1)
    (hNoSmall : ∀ i : Fin n, receipts I π (s.regularChain hc i.succ).val I.n =
      d1Medium I π (s.regularChain hc i.succ))
    (hSplit : ∀ i : Fin n, (receipts I π (s.regularChain hc i.succ).val I.n).card = 3 →
      Set.InjOn (fun a : Fin I.n => s.assignment (π a)) (receipts I π (s.regularChain hc i.succ).val I.n))
    (r : Fin (opt I))
    (hUnhit : ∀ i : Fin n, (receipts I π (s.regularChain hc i.succ).val I.n).card = 2 →
      ∀ a ∈ receipts I π (s.regularChain hc i.succ).val I.n, s.assignment (π a) ≠ r)
    (hHeavy : 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = r),
      itemWeight I.size s.d0 s.f1 t) : bins I π ≤ (17*opt I)/10 := by
  classical
  let A := Finset.univ.filter (fun t : Label I => s.assignment t = r)
  let Q := rowReserved I.size s.d0 s.f1 A
  let E := Q.map π.symm.toEmbedding
  let w (a : Fin I.n) := modifiedBonus I.size s.d0 s.f1 (π a)
  obtain ⟨B, hB, hrow⟩ := s.parity_h_rows_saturated hH r
  let d := π (binOpener I π B)
  have hdH : IsHItem I.size s.d0 s.f1 d := s.hBins_opener_isH hB
  have hdA : d ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrow⟩
  have hUnique : ∀ a ∈ A, IsHItem I.size s.d0 s.f1 a → a = d := fun a ha h =>
    s.hItem_unique_in_optRow h hdH ((Finset.mem_filter.mp ha).2.trans hrow.symm)
  have hPlan := regular_residue_row_reserve I.size s.d0 s.f1 A d hdA hdH hUnique
    (fun a _ => I.size_pos a) (s.feasible _) s.d0_small s.f1_huge
  have hE : E.card ≤ 2 := by simpa only [E,Finset.card_map] using hPlan.2 hHeavy
  have hEprops {a : Fin I.n} (ha : a ∈ E) :
      s.assignment (π a) = r ∧ modifiedBonus I.size s.d0 s.f1 (π a) ≤ 1/10 := by
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp ha
    have hb' := Finset.mem_filter.mp hb
    have he' : π a = b := by rw [← he]; exact π.apply_symm_apply b
    rw [he']
    exact ⟨(Finset.mem_filter.mp hb'.1).2,hb'.2.2⟩
  have hNoH : ∀ a ∈ E, ¬ IsHItem I.size s.d0 s.f1 (π a) := by
    intro a ha h
    have he := (hEprops ha).2
    rcases h with hd | ⟨hh,hf'⟩
    · rw [modifiedBonus,if_pos hd] at he
      linarith only [he,I.size_pos (π a)]
    · have hn : s.d0 ≠ some (π a) := fun hd => (not_lt_of_ge (s.d0_small _ hd)) hh
      rw [modifiedBonus,if_neg hn,if_neg hf',if_pos hh] at he
      norm_num at he
  have hD2 : D2Trace I π (s.regularChain hc).toEmbedding E := by
    apply s.d2Trace_of_paid_two hN.classPairs hc E
    intro i
    let C := (s.regularChain hc).toEmbedding
    let R := receipts I π (C i.succ).val I.n
    obtain ⟨u,v,huv,hu,hv⟩ := (s.d2Trace_empty hN.classPairs hc).paid_two i
    have hu' : u ∈ R := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
    have hv' : v ∈ R := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
    have hTwo : 2 ≤ R.card := by
      have hh := Finset.card_le_card (show ({u,v} : Finset (Fin I.n)) ⊆ R by
        exact Finset.insert_subset_iff.mpr ⟨hu',Finset.singleton_subset_iff.mpr hv'⟩)
      simpa only [Finset.card_pair huv] using hh
    have hp := enough_paid_of_reserved_row (fun a : Fin I.n => s.assignment (π a)) r R E
      (fun _ ha => (hEprops ha).1) hE hTwo (by
        intro h2
        exact Finset.disjoint_left.mpr fun a ha he => hUnhit i h2 a ha (hEprops he).1) (by
        intro h3 a ha b hb he
        exact hSplit i h3 ha hb he)
    rw [show R = d1Medium I π (C i.succ) from hNoSmall i] at hp
    obtain ⟨T,hT,h2⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h2
    exact ⟨a,b,hab,hT (by simp [he]),hT (by simp [he])⟩
  have hUpper := s.parity_global_reserved_upper r (∑ a ∈ E, w a) (by
    simpa [E,Q,A,w,Finset.sum_map] using hPlan.1)
  apply s.e3_cap_of_paid_reserve hc hf (by omega) E hNoH _ hUpper
  exact s.e3_paid_retained_bound hc hN hf hH hk hmod hρ hRes E hE hD2

/-- The geometry genuinely used by E.3: later regular successors have no
small receipts, and every later rank-three successor splits its three rows.
This is not a premise about the selected reserve. -/
structure E3SuccessorGeometry (s : ClassSelection I π) : Prop where
  noSmall : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
    receipts I π (s.regularChain hc i.succ).val I.n = d1Medium I π (s.regularChain hc i.succ)
  rankThreeSplit : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
    (receipts I π (s.regularChain hc i.succ).val I.n).card = 3 →
      Set.InjOn (fun a : Fin I.n => s.assignment (π a)) (receipts I π (s.regularChain hc i.succ).val I.n)

private theorem e3_three_positions {B : Fin (bins I π)}
    (h3 : (receipts I π B.val I.n).card = 3) (hn : (receipts I π B.val I.n).card ≠ 1) :
    ∃ t : Fin I.n, IsThirdReceipt B hn t ∧
      receipts I π B.val I.n = {binOpener I π B, binSecond I π B hn,t} := by
  classical
  let R := receipts I π B.val I.n
  let a := binOpener I π B
  let b := binSecond I π B hn
  have ha : a ∈ R := binOpener_mem I π B
  have hb' := binSecond_mem_erase I π B hn
  have hb : b ∈ R.erase a := hb'
  have hTail : ((R.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, show R.card = 3 from h3]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hTail
  have hbt : b < t := by
    have hmem : t ∈ (R.erase a).erase b := by rw [ht]; simp
    have hm := Finset.mem_erase.mp hmem
    apply lt_of_le_of_ne _ hm.1.symm
    exact Finset.min'_le _ _ hm.2
  have hat : a < t := (binOpener_lt_binSecond I π B hn).trans hbt
  have htR : t ∈ R := by
    have hmem : t ∈ (R.erase a).erase b := by rw [ht]; simp
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
  have hR : R = {a,b,t} := by
    rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, ht]
  refine ⟨t,⟨Fin.ext (mem_receipts.mp htR).2.symm,?_⟩,hR⟩
  ext k
  simp only [mem_receipts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hkt,hkB⟩
    have hk : k ∈ R := mem_receipts.mpr ⟨k.isLt,hkB⟩
    rw [hR,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (lt_irrefl _ hkt).elim
  · rintro (rfl | rfl)
    · exact ⟨hat,(mem_receipts.mp ha).2⟩
    · exact ⟨hbt,(mem_receipts.mp (Finset.mem_of_mem_erase hb)).2⟩

/-- Convert the selected rows of a genuine opening triple into the
injectivity premise on the entire actual three-receipt bin. The nonhuge
opener follows from the three non-small receipts and the common size bound. -/
theorem e3_geometry_of_third_rows
    (hNoDust : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
      ∀ t ∈ receipts I π (s.regularChain hc i.succ).val I.n, 1/6 < I.size (π t))
    (hThirdRows : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
      let B := s.regularChain hc i.succ
      (receipts I π B.val I.n).card = 3 → ∀ hn t, IsThirdReceipt B hn t →
        I.size (π (binOpener I π B)) ≤ 1/2 →
        s.assignment (π (binOpener I π B)) ≠ s.assignment (π (binSecond I π B hn)) ∧
        s.assignment (π (binOpener I π B)) ≠ s.assignment (π t) ∧
        s.assignment (π (binSecond I π B hn)) ≠ s.assignment (π t)) : s.E3SuccessorGeometry := by
  classical
  refine ⟨?_,?_⟩
  · intro n hc i
    apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
    exact fun t ht => Finset.mem_filter.mpr ⟨ht,hNoDust hc i t ht⟩
  · intro n hc i h3
    let B := s.regularChain hc i.succ
    have hn : (receipts I π B.val I.n).card ≠ 1 := by rw [show _ = 3 from h3]; decide
    obtain ⟨t,ht,hR⟩ := e3_three_positions h3 hn
    let a := binOpener I π B
    let b := binSecond I π B hn
    change IsThirdReceipt B hn t at ht
    change receipts I π B.val I.n = {a,b,t} at hR
    have hab : a ≠ b := (binOpener_lt_binSecond I π B hn).ne
    have ha : a ∈ receipts I π B.val t.val := by
      rw [ht.2]
      change a ∈ ({a,b} : Finset (Fin I.n))
      simp
    have hb : b ∈ receipts I π B.val t.val := by
      rw [ht.2]
      change b ∈ ({a,b} : Finset (Fin I.n))
      simp
    have hat : a ≠ t := fun he => (mem_receipts.mp ha).1.ne (congrArg Fin.val he)
    have hbt : b ≠ t := fun he => (mem_receipts.mp hb).1.ne (congrArg Fin.val he)
    have hFirst : I.size (π a) ≤ 1/2 := by
      have hLoad := ((s.mem_commonBins B).mp (s.regularBins_subset_common (s.regularChain_mem hc i.succ))).2.2
      unfold bfLoad at hLoad
      rw [load_eq_sum_receipts I π _ _ le_rfl,hR,Finset.sum_insert (by simp [hab,hat]),Finset.sum_pair hbt] at hLoad
      have hB := hNoDust hc i b (Finset.mem_of_mem_erase (binSecond_mem_erase I π B hn))
      have hT := hNoDust hc i t (mem_receipts.mpr ⟨t.isLt,(congrArg Fin.val ht.1).symm⟩)
      change I.size (π a)+(I.size (π b)+I.size (π t)) < 5/6 at hLoad
      linarith only [hLoad,hB,hT]
    obtain ⟨hab',hat',hbt'⟩ := hThirdRows hc i h3 hn t ht hFirst
    intro u hu v hv he
    change u ∈ receipts I π B.val I.n at hu
    change v ∈ receipts I π B.val I.n at hv
    rw [hR,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | rfl | exact (hab' he).elim | exact (hat' he).elim | exact (hbt' he).elim |
      exact (hab' he.symm).elim | exact (hat' he.symm).elim | exact (hbt' he.symm).elim

/-- Clock-based form of the remaining geometry obligation, invoking the
actual normalized opening-triple split. -/
theorem e3_geometry_of_third_clock (hN : s.NormalizedClassTrace)
    (hNoDust : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
      ∀ t ∈ receipts I π (s.regularChain hc i.succ).val I.n, 1/6 < I.size (π t))
    (hThirdClock : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
      let B := s.regularChain hc i.succ
      (receipts I π B.val I.n).card = 3 → ∀ hn t, IsThirdReceipt B hn t →
        (stateAfter I π t.val).length = B.val+1) : s.E3SuccessorGeometry := by
  apply s.e3_geometry_of_third_rows hNoDust
  intro n hc i B h3 hn t ht hFirst
  exact (hN.adjacentTriple B hn t ht hFirst (hThirdClock hc i h3 hn t ht)).2

/-- The regular OPT≥8 cap from the actual normalized trace, with only
E.3 successor geometry left as an explicit input. The residue, H coverage,
strict row weights, regular count and both parity alternatives are derived. -/
theorem e3_cap_of_normalized_geometry (hN : s.NormalizedClassTrace)
    (hk8 : 8 ≤ opt I) (hf : s.freakyBins = ∅) (hGeom : s.E3SuccessorGeometry) :
    bins I π ≤ (17*opt I)/10 := by
  classical
  by_contra! hBadLt
  have hBad : ¬ bins I π ≤ (17*opt I)/10 := not_le_of_gt hBadLt
  obtain ⟨hW,hU⟩ := s.classified_weight_of_normalized_violation hN hk8 hBad
  obtain ⟨hRes,hMod⟩ := s.classified_residual_of_weight hBad hW hU
  have hResR : (bins I π : ℝ) = (17/10 : ℝ)*opt I + 1/10 := by
    have he : (10 : ℝ)*bins I π = (17 : ℝ)*opt I+1 := by exact_mod_cast hRes
    linarith only [he]
  have hk17 : 17 ≤ opt I := by omega
  have hW' : (bins I π : ℝ)-1/5 < ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b := by
    rw [sum_bfWeight]
    exact hW
  have hOut : (s.hBins.card : ℝ) ≤ ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
    have h5 := s.five_hBins_of_violation (by omega) hBad
    cases hd : s.d0 with
    | none => simpa only [hd] using (s.hBins_weight_no_d0 hd (Finset.card_pos.mp (by omega))).le
    | some z => simpa only [hd] using (s.hBins_weight_of_d0 hd (by omega)).le
  have hCapped := s.capped_common_regular_actual hN hk8 hBad hf
  have hH := s.saturated_of_capped_residue hBad hResR hW' hCapped hOut
  have hHeavy (r : Fin (opt I)) : 8/5 < ∑ a ∈ Finset.univ.filter (fun a : Label I => s.assignment a = r),
      itemWeight I.size s.d0 s.f1 a := (s.opt_rows_above_and_have_H_of_residue hResR hW' r).1
  have hCount := s.regular_count_actual hN (by omega) hBad 1 le_rfl hResR.ge
  have hPos : 0 < s.regularBins.card := by
    by_contra! h
    have h' : (s.regularBins.card : ℝ) ≤ 0 := by exact_mod_cast h
    linarith only [h',hCount,show (0 : ℝ) ≤ opt I from Nat.cast_nonneg _]
  obtain ⟨n,hc⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  have hρ : opt I + 1 < 2*(n+1) := by
    rw [hc] at hCount
    exact_mod_cast (show (opt I : ℝ) + 1 < 2*((n : ℝ)+1) by push_cast at hCount; linarith only [hCount])
  have hHalf := (s.common_load_gt_half_of_violation hN (by omega)
    (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))).le
  rcases s.parity_regular_cap_or_unhit_row hc hN hf hH hk17 hMod hρ hResR (hGeom.noSmall hc) hHalf hHeavy with h | ⟨r,hr⟩
  · exact hBad h
  · exact hBad (s.e3_cap_of_unhit_row hc hN hf hH hk17 hMod hρ hRes
      (hGeom.noSmall hc) (hGeom.rankThreeSplit hc) r hr (hHeavy r))

end BFAbsolute.DosaSgall.ClassSelection
