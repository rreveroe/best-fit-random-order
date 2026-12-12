import BFAbsolute.Head.DosaSgallStructureVolumeClasses
import BFAbsolute.Head.DosaSgallClassesFreaky
import BFAbsolute.Head.DosaSgallSevenVolume

/-! Dósa–Sgall Lemma 4.5(i)–(ii) for actual normalized classes. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

private theorem lowopt_pos (I : Instance) : 0 < opt I := by
  let j : Label I := ⟨0, I.n_pos⟩
  have hs : I.size j ≤ volume I := Finset.single_le_sum (fun i _ => (I.size_pos i).le) (Finset.mem_univ j)
  have h : 0 < (opt I : ℝ) := (I.size_pos j).trans_le (hs.trans (volume_le_opt I))
  exact_mod_cast h

/-- The strict two bound follows from pair separation on the actual final
bins; no normalization is needed. -/
theorem bins_lt_twice_opt (I : Instance) (π : Order I) : bins I π < 2 * opt I := by
  by_contra! h
  have hb : 2 ≤ bins I π := by have := lowopt_pos I; omega
  have hs := sum_actual_load_gt_half_card I π Finset.univ (by simpa using hb)
  rw [sum_all_final_loads I π] at hs
  have hc : (2 : ℝ) * (opt I : ℝ) ≤ (bins I π : ℝ) := by exact_mod_cast h
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  linarith [volume_le_opt I]

private theorem lowopt_card_rest (S : Finset (Fin (bins I π))) :
    (Finset.univ \ S).card + S.card = bins I π := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)

private theorem lowopt_sum_rest (S : Finset (Fin (bins I π))) :
    (∑ b ∈ S, bfLoad I π b) + (∑ b ∈ Finset.univ \ S, bfLoad I π b) = volume I := by
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  exact sum_all_final_loads I π

private theorem lowopt_triple_impossible (h4 : 4 ≤ opt I) (hB : bins I π + 1 = 2 * opt I)
    (S : Finset (Fin (bins I π))) (hS : S.card = 3)
    (hload : 2 ≤ ∑ b ∈ S, bfLoad I π b) : False := by
  have hc := lowopt_card_rest (π := π) S
  have hc' : ((Finset.univ \ S).card : ℝ) + 4 = 2 * (opt I : ℝ) := by
    exact_mod_cast (show (Finset.univ \ S).card + 4 = 2 * opt I by omega)
  have hr := sum_actual_load_gt_half_card I π (Finset.univ \ S) (by omega)
  change _ < ∑ b ∈ Finset.univ \ S, bfLoad I π b at hr
  linarith [lowopt_sum_rest (π := π) S, volume_le_opt I]

namespace ClassSelection

variable (s : ClassSelection I π)

/-- Exact volume partition of the actual four paper classes. -/
theorem actual_class_total_load :
    (∑ b ∈ s.hBins, bfLoad I π b) + (∑ b ∈ s.bigBins, bfLoad I π b) +
      (∑ b ∈ s.commonBins, bfLoad I π b) = volume I := by
  rw [← Finset.sum_union s.hBins_big_disjoint,
    ← Finset.sum_union s.hBins_big_common_disjoint, s.classBins_union]
  exact sum_all_final_loads I π

/-- A triple of actual regular or big bins has total load greater than two.
The latest classified opening pair works even if it is `F` in the big class. -/
theorem triple_big_regular_load (hn : s.AdjacentClassPairs) (hlast : NoFitsAfterLast I π)
    (T : Finset (Fin (bins I π))) (hT : T ⊆ s.bigBins ∪ s.regularBins) (hc : T.card = 3) :
    2 < ∑ b ∈ T, bfLoad I π b := by
  classical
  have hne := Finset.card_pos.mp (by omega : 0 < T.card)
  let z := T.max' hne
  have hz : z ∈ T := Finset.max'_mem T hne
  have hp : (T.erase z).card = 2 := by have he := Finset.card_erase_add_one hz; omega
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hp
  have hu : u ∈ T.erase z := by simp [heq]
  have hv : v ∈ T.erase z := by simp [heq]
  have hut : u < z := lt_of_le_of_ne (Finset.le_max' T u (Finset.mem_of_mem_erase hu)) (Finset.mem_erase.mp hu).1
  have hvt : v < z := lt_of_le_of_ne (Finset.le_max' T v (Finset.mem_of_mem_erase hv)) (Finset.mem_erase.mp hv).1
  have hzc : z ∈ s.bigBins ∨ z ∈ s.commonBins :=
    (Finset.mem_union.mp (hT hz)).imp id (fun hb => s.regularBins_subset_common hb)
  obtain ⟨c, d, ho⟩ := s.d44OpeningPair_of_big_or_common hn hzc
  have hs := Finset.sum_erase_add T (bfLoad I π) hz
  rw [heq, Finset.sum_pair huv] at hs
  linarith [d44_ordered_pair_bound hlast ho hut, d44_ordered_pair_bound hlast ho hvt]

private theorem four_freaky_impossible (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    (hk : opt I = 4) (hH : s.hBins.card = 4) (hbig : s.bigBins.card = 1)
    (hc : s.commonBins.card = 2) {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) : False := by
  obtain ⟨G, hFG⟩ := (s.mem_freakyBins F).mp hF
  have hSub : ({F, G} : Finset (Fin (bins I π))) ⊆ s.commonBins := by
    simp [Finset.insert_subset_iff, hFG.2.1, hFG.2.2.1]
  have hne : F ≠ G := hFG.2.2.2.1.ne.symm
  have hcommon : ({F, G} : Finset (Fin (bins I π))) = s.commonBins :=
    Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hne, hc])
  obtain ⟨_, j₀, _, hd₀, _, _, _, _, hsmall⟩ := s.freakyCompetitor_witness hn hv hFG
  have hHvol := s.hBins_load_of_d0 hd₀
  rw [hH] at hHvol
  have hdsize := s.d0_small _ hd₀
  have hBvol := Finset.sum_le_sum (s := s.bigBins) (fun b hb => ((s.mem_bigBins b).mp hb).2.2)
  simp only [Finset.sum_const, hbig, nsmul_eq_mul, Nat.cast_one, one_mul] at hBvol
  have htotal := s.actual_class_total_load
  rw [← hcommon, Finset.sum_pair hne] at htotal
  have hopt : volume I ≤ 4 := by simpa [hk] using volume_le_opt I
  linarith

/-- Lemma 4.5(i). An actual normalized violation has OPT at least seven.
Only adjacent opening pairs and last-receipt refusal are used here. -/
theorem opt_ge_seven_of_violation (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    (hbad : 17 * opt I < 10 * bins I π) : 7 ≤ opt I := by
  classical
  by_contra! hk7
  have hBlt := bins_lt_twice_opt I π
  have hcases : opt I = 1 ∨ opt I = 2 ∨ opt I = 3 ∨ opt I = 4 ∨ opt I = 5 ∨ opt I = 6 := by
    have := lowopt_pos I
    omega
  have h4 : 4 ≤ opt I := by
    rcases hcases with hk | hk | hk | hk | hk | hk <;> rw [hk] at hbad hBlt ⊢ <;> omega
  have hB : bins I π + 1 = 2 * opt I := by
    rcases hcases with hk | hk | hk | hk | hk | hk <;> rw [hk] at hbad hBlt ⊢ <;> omega
  have hlast := noFitsAfterLast_of_laterRefusal hv
  have htotal := s.classBins_card
  have hH := s.hBins_card_le_opt
  have hsplit := s.regular_freaky_card
  have hfr := s.freakyBins_card_le_one
  have hrdis : Disjoint s.bigBins s.regularBins :=
    (s.classBins_disjoint (c := .big) (d := .common) (by decide)).mono_right s.regularBins_subset_common
  by_cases hbr : 3 ≤ s.bigBins.card + s.regularBins.card
  · rw [← Finset.card_union_of_disjoint hrdis] at hbr
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hbr
    exact lowopt_triple_impossible h4 hB T hc (s.triple_big_regular_load hn hlast T hT hc).le
  · by_cases hc : 3 ≤ s.commonBins.card
    · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hc
      have hTbig : T ⊆ s.commonBins ∪ s.bigBins := hT.trans Finset.subset_union_left
      have hTvol := s.common_big_subset_volume hn hlast T hTbig
        (by rw [Finset.inter_eq_left.mpr hT, hTc])
      rw [hTc] at hTvol
      exact lowopt_triple_impossible h4 hB T hTc (by linarith)
    · have hk : opt I = 4 := by omega
      have hH4 : s.hBins.card = 4 := by omega
      have hfr1 : s.freakyBins.card = 1 := by omega
      obtain ⟨F, hF⟩ := Finset.card_pos.mp (by omega : 0 < s.freakyBins.card)
      obtain ⟨G, hFG⟩ := (s.mem_freakyBins F).mp hF
      have hg := s.competitor_regular hFG
      have hrg : 0 < s.regularBins.card := Finset.card_pos.mpr ⟨G, hg⟩
      exact s.four_freaky_impossible hn hv hk hH4 (by omega) (by omega) hF

/-- Integer-floor form of the low-OPT cap for actual normalized instances. -/
theorem cap_of_opt_le_six (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π) (hk : opt I ≤ 6) :
    bins I π ≤ (17 * opt I) / 10 := by
  by_contra! hb
  have ho := s.opt_ge_seven_of_violation hn hv (by omega)
  omega

private theorem lowopt_pair_separation {a b : Fin (bins I π)} (hne : a ≠ b) :
    1 < bfLoad I π a + bfLoad I π b := by
  rw [bfLoad, bfLoad, load_eq_get _ a, load_eq_get _ b]
  exact pair_load_gt_one I π I.n le_rfl a b hne

/-- After a common bin of load at most a half, every actual opener is huge
and fails in every other final bin. Normalization (ii) forces each such
later bin to be dedicated. -/
theorem later_dedicated_of_light_common (hn : RefusedReceiptSingleton I π)
    {C b : Fin (bins I π)} (hcb : C < b) (hC : bfLoad I π C ≤ 1 / 2) :
    b ∈ s.dedicatedBins := by
  let j := binOpener I π b
  have hOld : C.val < (stateAfter I π j.val).length := by
    rw [(binOpener_opens I π b).2]
    exact hcb
  have hRef : 1 < bfLoad I π C + I.size (π j) := by
    let i : Fin (stateAfter I π j.val).length := ⟨C.val, hOld⟩
    have hr := (target_eq_none_iff _ _).mp (binOpener_opens I π b).1 i
    rw [← load_eq_get _ i] at hr
    have hmono : load (stateAfter I π j.val) C.val ≤ bfLoad I π C := by
      rw [bfLoad, load_eq_sum_receipts I π C.val _ j.isLt.le, load_eq_sum_receipts I π C.val _ le_rfl]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_receipts.mpr ⟨k.isLt, (mem_receipts.mp hk).2⟩) (fun k _ _ => (I.size_pos (π k)).le)
    change 1 < load (stateAfter I π j.val) C.val + I.size (π j) at hr
    linarith
  have hhuge : 1 / 2 < I.size (π j) := by linarith
  have hdest : destAt I π j = b.val := congrArg Fin.val (finalDest_binOpener I π b)
  have ht := hn b j hdest (fun a _ => by
    by_cases he : a = C
    · simpa only [he] using hRef
    · linarith [lowopt_pair_separation he])
  exact (s.mem_dedicatedBins b).mpr (by simp [ht])

/-- A light nonsingleton common bin also rules out a designated small
singleton anywhere, by actual final pair separation. -/
theorem no_d0_of_light_common {C : Fin (bins I π)} (hm : C ∈ s.commonBins)
    (hC : bfLoad I π C ≤ 1 / 2) : s.d0 = none := by
  cases hd : s.d0 with
  | none => rfl
  | some a =>
    obtain ⟨D, j, hD, _⟩ := s.small_of_d0 a hd
    have hne : D ≠ C := by
      intro he; subst D
      exact ((s.mem_commonBins C).mp hm).1 (by simp [hD.1])
    have hsep := lowopt_pair_separation (π := π) hne
    rw [bfLoad_singleton I π D j hD.1] at hsep
    linarith [hD.2]

/-- Lemma 4.5(ii). The half-load family always has at least two bins: if no
bin is dedicated, adjoin an arbitrary other actual bin to the light common
bin. Thus no nonempty dedicated suffix is assumed. -/
theorem common_load_gt_half_of_violation (hn : s.NormalizedClassTrace)
    (hbad : 17 * opt I < 10 * bins I π) {C : Fin (bins I π)} (hm : C ∈ s.commonBins) :
    1 / 2 < bfLoad I π C := by
  classical
  by_contra! hC
  have ho := s.opt_ge_seven_of_violation hn.classPairs hn.laterRefusal hbad
  have hlast := noFitsAfterLast_of_laterRefusal hn.laterRefusal
  let S := insert C s.dedicatedBins
  have hCd : C ∉ s.dedicatedBins := by
    intro hd; exact ((s.mem_commonBins C).mp hm).1 ((s.mem_dedicatedBins C).mp hd)
  have hS : S.card = s.dedicatedBins.card + 1 := Finset.card_insert_of_notMem hCd
  have hD : s.dedicatedBins.card ≤ opt I := by have := s.dedicated_add_hugeFirst_le_opt; omega
  have hOther (b : Fin (bins I π)) (hb : b ∉ S) : 3 / 4 < bfLoad I π b := by
    have hne : b ≠ C := fun he => hb (he ▸ Finset.mem_insert_self C s.dedicatedBins)
    rcases lt_or_gt_of_ne hne with hh | hh
    · let x := ((2 / 3 : ℝ) - bfLoad I π C) / 2
      have hl : bfLoad I π C = 2 / 3 - 2 * x := by dsimp [x]; ring
      have hb' := s.light_before_actual hn.classPairs hlast (Or.inr hm) hh hl
      dsimp [x] at hb'
      linarith
    · exact (hb (Finset.mem_insert_of_mem (s.later_dedicated_of_light_common hn.refusedSingleton hh hC))).elim
  have hB : 2 ≤ bins I π := by omega
  have hA : ∃ A : Finset (Fin (bins I π)), S ⊆ A ∧ 2 ≤ A.card ∧ A.card ≤ opt I + 1 := by
    by_cases hs : 2 ≤ S.card
    · exact ⟨S, fun _ hb => hb, hs, by omega⟩
    · have hR := lowopt_card_rest (π := π) S
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
      have hb' := (Finset.mem_sdiff.mp hb).2
      refine ⟨insert b S, Finset.subset_insert _ _, ?_, ?_⟩ <;>
        rw [Finset.card_insert_of_notMem hb'] <;> omega
  obtain ⟨A, hSA, hA2, hAhi⟩ := hA
  have hRest (b : Fin (bins I π)) (hb : b ∈ Finset.univ \ A) : (3 / 4 : ℝ) ≤ bfLoad I π b :=
    (hOther b (fun hs => (Finset.mem_sdiff.mp hb).2 (hSA hs))).le
  have hR := Finset.sum_le_sum hRest
  simp only [Finset.sum_const, nsmul_eq_mul] at hR
  have hAl := sum_actual_load_gt_half_card I π A hA2
  change _ < ∑ b ∈ A, bfLoad I π b at hAl
  have hcard := lowopt_card_rest (π := π) A
  have hcardR : ((Finset.univ \ A).card : ℝ) + (A.card : ℝ) = bins I π := by exact_mod_cast hcard
  have hAhiR : (A.card : ℝ) ≤ (opt I : ℝ) + 1 := by exact_mod_cast hAhi
  have hoR : (7 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast ho
  have hbR : 17 * (opt I : ℝ) + 1 ≤ 10 * (bins I π : ℝ) := by
    exact_mod_cast (show 17 * opt I + 1 ≤ 10 * bins I π by omega)
  linarith [lowopt_sum_rest (π := π) A, volume_le_opt I]

end ClassSelection
end BFAbsolute.DosaSgall
