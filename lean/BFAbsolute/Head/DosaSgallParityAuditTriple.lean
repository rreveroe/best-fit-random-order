import BFAbsolute.Head.DosaSgallParityAuditUnhit
import BFAbsolute.Head.DosaSgallStructureRegularTerminal
import BFAbsolute.Head.DosaSgallNormalizedResidue

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem e3_third_edge_unit {n : ℕ} (C : Fin (n+1) ↪ Fin (bins I π))
    (ht : D2Trace I π C ∅) (i : Fin n) (hLoad : 2/3 ≤ bfLoad I π (C i.castSucc)) :
    1 ≤ d2EdgeCharge C ∅ s.d0 s.f1 i := by
  obtain ⟨p,q,hEdge⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val+1; omega)
  obtain ⟨u,v,huv,hu,hv⟩ := ht.paid_two i
  have hm (t : Fin I.n) (ht : t ∈ d1Medium I π (C i.succ) \ (∅ : Finset (Fin I.n))) :
      t ∈ receipts I π (C i.succ).val I.n \ (∅ : Finset (Fin I.n)) :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1, (Finset.mem_sdiff.mp ht).2⟩
  exact charge_successor I π s.d0 s.f1 ∅ _ _ hLoad
    ⟨u,v,huv,hm u hu,hm v hv,(d1_medium_refusal hEdge (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal hEdge (Finset.mem_sdiff.mp hv).1).1⟩

set_option maxHeartbeats 1200000 in
/-- The actual unit-charge chain with a single strengthened edge closes
in all regular load regimes. In the light-terminal case the singleton
marker is a receipt from outside the regular chain: it reserves no
regular bonus and only identifies the omitted edge in the D.2 sum. -/
theorem e3_cap_of_boosted_regular_edge {n : ℕ} (hc : s.regularBins.card = n+1)
    (hN : s.NormalizedClassTrace) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I) (hm : opt I % 10 = 7)
    (hρ : opt I + 1 < 2*(n+1)) (hRes : (bins I π : ℝ) = (17/10)*opt I + 1/10)
    (j : Fin n) (hBoost : (11/10 : ℝ) < d2EdgeCharge (s.regularChain hc).toEmbedding ∅ s.d0 s.f1 j) :
    bins I π ≤ (17*opt I)/10 := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let w := d2EdgeCharge C ∅ s.d0 s.f1
  let S := (Finset.univ : Finset (Fin n)).erase j
  have ht := s.d2Trace_empty hN.classPairs hc
  have hS : (S.card : ℝ) + 1 = n := by
    exact_mod_cast (by simpa only [S,Finset.card_univ,Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ j))
  have hsum : (∑ i ∈ S, w i) + w j = ∑ i, w i := Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hFirst : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (C 0) :=
    Finset.sum_nonneg fun a _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π a)).le)
  have hBad : ¬ bins I π ≤ (17*opt I)/10 := by
    intro h
    have hn : 10*bins I π ≤ 17*opt I := by omega
    have hr : (10 : ℝ)*bins I π ≤ (17 : ℝ)*opt I := by exact_mod_cast hn
    linarith only [hRes,hr]
  have hRet : (n : ℝ)+1-1/10 ≤ d2RegularWeight C ∅ s.d0 s.f1 := by
    by_cases hLast : bfLoad I π (C (Fin.last n)) < 2/3
    · let x := (2/3 - bfLoad I π (C (Fin.last n)))/2
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hLight : bfLoad I π (C (Fin.last n)) = 2/3 - 2*x := by dsimp [x]; ring
      have hHalf : 1/2 ≤ bfLoad I π (C (Fin.last n)) :=
        (s.common_load_gt_half_of_violation hN (by omega)
          (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))).le
      obtain ⟨D,hD⟩ := Finset.card_pos.mp (by omega : 0 < s.hBins.card)
      let a := binOpener I π D
      let E : Finset (Fin I.n) := {a}
      let mark : Option (Fin (n+1) × Fin I.n) := some (j.castSucc,a)
      have hApart (k : Fin (n+1)) : a ∉ receipts I π (C k).val I.n := by
        intro hk'
        have hEq : D = C k := Fin.ext ((mem_receipts.mp (binOpener_mem I π D)).2.trans (mem_receipts.mp hk').2.symm)
        exact Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hD)
          (hEq.symm ▸ s.regularBins_subset_common (s.regularChain_mem hc k))
      have hSame (k : Fin (n+1)) : retainedBonus I π s.d0 s.f1 E (C k) = retainedBonus I π s.d0 s.f1 ∅ (C k) := by
        have he : receipts I π (C k).val I.n \ E = receipts I π (C k).val I.n := by
          ext t
          simp only [E,Finset.mem_sdiff,Finset.mem_singleton]
          exact ⟨And.left,fun ht => ⟨ht,fun he => hApart k (he ▸ ht)⟩⟩
        simp [retainedBonus,he]
      have hTrace : D2Trace I π C E := by
        refine ⟨ht.ordered_edges,?_⟩
        intro i
        obtain ⟨u,v,huv,hu,hv⟩ := ht.paid_two i
        have hm (a' : Fin I.n) (ha' : a' ∈ d1Medium I π (C i.succ) \ (∅ : Finset (Fin I.n))) :
            a' ∈ d1Medium I π (C i.succ) \ E := by
          have hr := (Finset.mem_sdiff.mp ha').1
          exact Finset.mem_sdiff.mpr ⟨hr,fun he => hApart i.succ ((Finset.mem_singleton.mp he) ▸ (Finset.mem_filter.mp hr).1)⟩
        exact ⟨u,v,huv,hm u hu,hm v hv⟩
      have hAlpha : 8 ≤ d2Alpha C E mark := by
        by_cases h17 : opt I = 17
        · have h17R : (opt I : ℝ) = 17 := by exact_mod_cast h17
          have hb : (bins I π : ℝ) = 29 := by linarith only [h17R,hRes]
          have h4 := s.parity_opt17_rank_four_bound hc hN.classPairs hf h17 (by exact_mod_cast hb) hH hx hHalf hLight
          have hsub : d2Rank4 C E mark ⊆ d2Rank4 C ∅ none := by
            intro i hi
            obtain ⟨_,hel,hr⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hel.1,by simp,by simp [d2FreakyGap]⟩,hr⟩
          have h4' := (Finset.card_le_card hsub).trans h4
          by_contra! hα
          have hct := d2_eligible_count hTrace mark (by simp [E])
          have h5 := d2_low_alpha_many_rank_four C E mark (by omega) hα
          omega
        · exact (d2_alpha_count hTrace mark (by simp [E])).2.1 (by omega)
      have hSp := d2_freaky_splice hTrace j s.d0 s.f1 hx hHalf hLight hAlpha
      have hW : d2RegularWeight C E s.d0 s.f1 = d2RegularWeight C ∅ s.d0 s.f1 := by
        unfold d2RegularWeight
        exact Finset.sum_congr rfl (fun k _ => by rw [hSame])
      have hEdge : d2EdgeCharge C E s.d0 s.f1 j = w j := by
        unfold w
        unfold d2EdgeCharge
        rw [hSame]
      change _ ≤ d2RegularWeight C E s.d0 s.f1 - d2EdgeCharge C E s.d0 s.f1 j at hSp
      rw [hW,hEdge] at hSp
      change 11/10 < w j at hBoost
      linarith only [hSp,hBoost]
    · by_cases hInner : ∃ l : Fin n, bfLoad I π (C l.castSucc) < 2/3
      · obtain ⟨l,hl⟩ := hInner
        let x := 2/3 - bfLoad I π (C l.castSucc)
        have hx : 0 < x := sub_pos.mpr hl
        have hLight : bfLoad I π (C l.castSucc) = 2/3-x := by dsimp [x]; ring
        have hRest := case2_subsum ht l s.d0 s.f1 hx hLight S
        change _ < (6/5)*bfLoad I π (C (Fin.last n)) + ∑ i ∈ S, w i at hRest
        change 11/10 < w j at hBoost
        rw [d2_regular_weight_eq]
        change _ ≤ (6/5)*bfLoad I π (C (Fin.last n)) + (∑ i, w i) + _
        linarith only [hRest,hsum,hS,hBoost,hFirst,hx]
      · have hRest : (S.card : ℝ) ≤ ∑ i ∈ S, w i := by
          have he := Finset.sum_le_sum (s := S) (f := fun _ => (1 : ℝ)) (g := w)
            (fun i _ => s.e3_third_edge_unit C ht i (le_of_not_gt fun hi => hInner ⟨i,hi⟩))
          simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using he
        change 11/10 < w j at hBoost
        rw [d2_regular_weight_eq]
        change _ ≤ (6/5)*bfLoad I π (C (Fin.last n)) + (∑ i, w i) + _
        linarith only [hRest,hsum,hS,hBoost,hFirst,le_of_not_gt hLast]
  rw [s.regularChain_weight_eq_sub_reserved hc ∅ (by simp), Finset.sum_empty,sub_zero] at hRet
  have hC : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union,hf,Finset.union_empty]
  have hCard : (s.hBins.card : ℝ)+s.bigBins.card+(n+1 : ℝ) = bins I π := by
    have hh := s.classBins_card
    rw [hC,hc] at hh
    exact_mod_cast hh
  have hW := s.classBins_sum_weight
  rw [hC] at hW
  have hHs : (s.hBins.card : ℝ) < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
    cases hd : s.d0 with
    | none => simpa only [hd] using s.hBins_weight_no_d0 hd (Finset.card_pos.mp (by omega))
    | some a => simpa only [hd] using s.hBins_weight_of_d0 hd (by omega)
  exact cap_of_strict_weight (bins I π) (opt I) _
    (by linarith only [hW,hRet,hCard,hHs,s.bigBins_weight]) s.bins_weight_le_opt

set_option maxHeartbeats 1000000 in
/-- Under the no-small premise, the actual three-receipt successors split
selected rows. Their immediate next BF opener exists (the terminal rank is
two), and cannot be dedicated or huge-first. A late third after a big/common
opener is ruled out by the respective actual charge. -/
theorem e3_geometry_of_regular_residue_no_dust (hN : s.NormalizedClassTrace)
    (hf : s.freakyBins = ∅) (hBad : ¬ bins I π ≤ (17*opt I)/10)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I) (hm : opt I % 10 = 7)
    (hRes : (bins I π : ℝ) = (17/10)*opt I + 1/10)
    (hNoDust : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
      ∀ t ∈ receipts I π (s.regularChain hc i.succ).val I.n, 1/6 < I.size (π t)) :
    s.E3SuccessorGeometry := by
  classical
  have hCommon := (s.capped_common_regular_actual hN (by omega) hBad hf).trans
    (Finset.sum_le_sum (fun b _ => s.capped_weight_le b))
  apply s.e3_geometry_of_third_rows hNoDust
  intro n hc i B h3 hBn t ht hFirst
  have hρ : opt I + 1 < 2*(n+1) := by
    have h := s.regular_count_actual hN (by omega) hBad 1 le_rfl hRes.ge
    rw [hc] at h
    exact_mod_cast (show (opt I : ℝ)+1 < 2*((n : ℝ)+1) by push_cast at h; linarith only [h])
  have hLastRank := s.rtr_terminal_rank_two_of_regular_residue hc hN hk hm hRes hf
  have hBmedium : receipts I π B.val I.n = d1Medium I π B := by
    apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
    exact fun j hj => Finset.mem_filter.mpr ⟨hj,hNoDust hc i j hj⟩
  have hiLast : i.succ ≠ Fin.last n := by
    intro he
    have hRank : (d1Medium I π B).card = 3 := by rwa [← hBmedium]
    dsimp [B] at hRank
    rw [he,hLastRank] at hRank
    omega
  have hiLt : i.val+1 < n := by
    have hne : i.val+1 ≠ n := fun hh => hiLast (Fin.ext hh)
    have := i.isLt
    omega
  let l : Fin n := ⟨i.val+1, hiLt⟩
  have hl : l.castSucc = i.succ := Fin.ext rfl
  let L := s.regularChain hc l.succ
  have hBL : B < L := by
    change s.regularChain hc i.succ < s.regularChain hc l.succ
    exact (s.regularChain hc).strictMono (by change i.val+1 < l.val+1; dsimp [l]; omega)
  have hLreg := s.regularChain_mem hc l.succ
  have hLcom := s.regularBins_subset_common hLreg
  have hBcom := s.regularBins_subset_common (s.regularChain_mem hc i.succ)
  let D : Fin (bins I π) := ⟨B.val+1, (Nat.succ_le_of_lt hBL).trans_lt L.isLt⟩
  have hBD : B < D := Nat.lt_succ_self _
  have hDL : D ≤ L := Nat.succ_le_of_lt hBL
  have hClass : D ∈ s.bigBins ∨ D ∈ s.commonBins := by
    have hh : D ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hh with hHB | hD
    · rcases Finset.mem_union.mp hHB with hD | hD
      · have hDL' : D < L := lt_of_le_of_ne hDL (fun he =>
          Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hD) (he.symm ▸ hLcom))
        rcases (s.mem_hBins D).mp hD with hd | hh
        · have hnL := ((s.mem_commonBins L).mp hLcom).1
          have hOp (F : Fin (bins I π)) : destAt I π (binOpener I π F) = F.val :=
            congrArg Fin.val (finalDest_binOpener I π F)
          have hn := hN.singletonSuffix _ _ (binOpener_strictMono I π hDL')
            (by rw [hOp]; exact (s.mem_dedicatedBins D).mp hd)
          rw [hOp] at hn
          exact (hnL hn).elim
        · exact (s.no_hugeFirst_before_common_of_residual_charge hN (by omega) hBad hCommon hh hLcom hDL').elim
      · exact Or.inl hD
    · exact Or.inr hD
  have hNoLate : ∀ k : Fin I.n, binOpener I π D < k → finalDest I π k = B → I.size (π k) ≤ 1/6 := by
    intro k hLate hDest
    rcases hClass with hD | hD
    · exact s.no_late_nonsmall_after_big_of_residual_charge hN (by omega) hBad hCommon hBcom hD hBD hLate hDest
    · have hReg : D ∈ s.regularBins := Finset.mem_sdiff.mpr ⟨hD,by simp [hf]⟩
      obtain ⟨z,hz⟩ := s.regularChain_index hc hReg
      have hzlo : i.succ < z := by
        have h : s.regularChain hc i.succ < s.regularChain hc z := hz.symm ▸ hBD
        exact (s.regularChain hc).lt_iff_lt.mp h
      have hzhi : z ≤ l.succ := by
        have h : s.regularChain hc z ≤ s.regularChain hc l.succ := hz.symm ▸ hDL
        exact (s.regularChain hc).le_iff_le.mp h
      have hzEq : z = l.succ := by
        apply Fin.ext
        change i.val+1 < z.val at hzlo
        change z.val ≤ l.val+1 at hzhi
        change z.val = l.val+1
        dsimp [l] at hzhi ⊢
        omega
      have hDEq : D = L := hz.symm.trans (congrArg (s.regularChain hc) hzEq)
      by_contra! hSize
      have hBoost := s.late_nonsmall_boosts_regular_edge hN hBcom hReg hBD hLate hDest hSize ∅ (by simp)
      rw [hDEq] at hBoost
      rw [← hl] at hBoost
      exact hBad (s.e3_cap_of_boosted_regular_edge hc hN hf hH hk hm hρ hRes l hBoost)
  have htR : t ∈ receipts I π B.val I.n := mem_receipts.mpr ⟨t.isLt,(congrArg Fin.val ht.1).symm⟩
  exact (s.third_receipt_rows_of_no_late hN (C := D) rfl hBn ht hFirst (hNoDust hc i t htR) hNoLate).2

/-- E.3 on the actual regular normalized violation. The only remaining
geometric premise is that later regular bins have no small receipts. -/
theorem e3_cap_of_normalized_no_dust (hN : s.NormalizedClassTrace)
    (hk8 : 8 ≤ opt I) (hf : s.freakyBins = ∅)
    (hNoDust : ∀ {n : ℕ} (hc : s.regularBins.card = n+1) (i : Fin n),
      ∀ t ∈ receipts I π (s.regularChain hc i.succ).val I.n, 1/6 < I.size (π t)) :
    bins I π ≤ (17*opt I)/10 := by
  by_contra! hBadLt
  have hBad : ¬ bins I π ≤ (17*opt I)/10 := not_le_of_gt hBadLt
  obtain ⟨hW,hU⟩ := s.classified_weight_of_normalized_violation hN hk8 hBad
  obtain ⟨hRes,hMod⟩ := s.classified_residual_of_weight hBad hW hU
  have hResR : (bins I π : ℝ) = (17/10 : ℝ)*opt I + 1/10 := by
    have he : (10 : ℝ)*bins I π = (17 : ℝ)*opt I+1 := by exact_mod_cast hRes
    linarith only [he]
  have hW' : (bins I π : ℝ)-1/5 < ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b := by
    rw [sum_bfWeight]; exact hW
  have hOut : (s.hBins.card : ℝ) ≤ ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
    have h5 := s.five_hBins_of_adjacent_violation hN.classPairs (by omega) hBad
    cases hd : s.d0 with
    | none => simpa only [hd] using (s.hBins_weight_no_d0 hd (Finset.card_pos.mp (by omega))).le
    | some z => simpa only [hd] using (s.hBins_weight_of_d0 hd (by omega)).le
  have hH := s.saturated_of_capped_residue hBad hResR hW' (s.capped_common_regular_actual hN hk8 hBad hf) hOut
  have hGeom := s.e3_geometry_of_regular_residue_no_dust hN hf hBad hH (by omega) hMod hResR hNoDust
  exact hBad (s.e3_cap_of_normalized_geometry hN hk8 hf hGeom)

end BFAbsolute.DosaSgall.ClassSelection
