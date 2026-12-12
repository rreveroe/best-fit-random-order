import BFAbsolute.Head.DosaSgallClassCounts
import BFAbsolute.Head.DosaSgallStructureVolumeClasses
import BFAbsolute.Head.DosaSgallClassesFreaky

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem low_common_card_le_two :
    (s.commonBins.filter (fun b => bfLoad I π b < 2 / 3)).card ≤ 2 := by
  classical
  let S := s.commonBins.filter (fun b => bfLoad I π b < 2 / 3)
  let A := S.filter fun b => s.specialBin = some b
  let B := S.filter fun b => s.specialBin ≠ some b
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    exact Option.some.inj ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have hlt (a b : Fin (bins I π)) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : False := by
    have hLa := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hLb := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hbC := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have hBin := (s.mem_commonBins b).mp hbC
    have hNot := (Finset.mem_filter.mp hb).2
    have hOp : I.size (π (binOpener I π b)) ≤ 1 / 2 := hBin.2.1.resolve_right hNot
    obtain ⟨j, hj, hmin, h⟩ := two_light_bins I π a b hab hLa.le hLb.le
    have he : j = binOpener I π b := le_antisymm (hmin _ (binOpener_mem I π b)) (binOpener_le I π b hj)
    rcases h with h | h
    · exact hBin.1 (by rw [h, Finset.card_singleton])
    · exact not_lt_of_ge hOp (he ▸ h)
  have hB : B.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    rcases lt_trichotomy a b with h | h | h
    · exact (hlt a b ha hb h).elim
    · exact h
    · exact (hlt b a hb ha h).elim)
  have he : S = A ∪ B := by
    ext a
    rw [Finset.mem_union]
    constructor
    · intro ha
      by_cases h : s.specialBin = some a
      · exact Or.inl (Finset.mem_filter.mpr ⟨ha, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h⟩)
    · rintro (ha | ha)
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp ha).1
  change S.card ≤ 2
  rw [he]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- Actual class-count lower bound, Lemma 4.5(iii), once the violation has
been shown to use at least seven OPT bins. -/
theorem five_hBins_of_violation (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) :
    5 ≤ s.hBins.card := by
  classical
  let S := s.commonBins.filter (fun b => bfLoad I π b < 2 / 3)
  let T := s.hBins ∪ S
  have hs : S.card ≤ 2 := s.low_common_card_le_two
  have ht : T.card ≤ s.hBins.card + 2 := (Finset.card_union_le _ _).trans (by omega)
  apply five_H_bins_of_two_light_others I π hk hbad s.hBins.card T ht
  intro b hb
  change (2 / 3 : ℝ) ≤ bfLoad I π b
  have hAll : b ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := by rw [s.classBins_union]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hAll with h | h
  · rcases Finset.mem_union.mp h with hH | hB
    · exact (hb (Finset.mem_union_left _ hH)).elim
    · exact (by norm_num : (2 / 3 : ℝ) ≤ 5 / 6).trans ((s.mem_bigBins b).mp hB).2.2
  · by_contra! hLight
    exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hLight⟩))

private theorem big_sum_load : (5 / 6 : ℝ) * s.bigBins.card ≤ ∑ b ∈ s.bigBins, bfLoad I π b := by
  have hs := Finset.sum_le_sum (s := s.bigBins) (fun b hb => ((s.mem_bigBins b).mp hb).2.2)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs

private theorem h_big_common_sum :
    (∑ b ∈ s.hBins, bfLoad I π b) + (∑ b ∈ s.bigBins, bfLoad I π b) +
      (∑ b ∈ s.commonBins, bfLoad I π b) = volume I := by
  rw [← Finset.sum_union s.hBins_big_disjoint, ← Finset.sum_union s.hBins_big_common_disjoint, s.classBins_union]
  exact sum_all_final_loads I π

private theorem h_common_disjoint : Disjoint s.hBins s.commonBins :=
  (Finset.disjoint_union_left.mp s.hBins_big_common_disjoint).1

private theorem at_least_three_common_actual (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hH : 5 ≤ s.hBins.card) : 3 ≤ s.commonBins.card := by
  have hd := s.h_common_disjoint
  let T := s.hBins ∪ s.commonBins
  have hT : T.card = s.hBins.card + s.commonBins.card := Finset.card_union_of_disjoint hd
  have hload := sum_actual_load_gt_half_card I π T (by rw [hT]; omega)
  have hload' : ((s.commonBins.card : ℝ) + s.hBins.card) / 2 < ∑ b ∈ T, bfLoad I π b := by
    change (T.card : ℝ) / 2 < ∑ b ∈ T, bfLoad I π b at hload
    rw [hT, Nat.cast_add, add_comm] at hload
    exact hload
  have hSum : (∑ b ∈ s.bigBins, bfLoad I π b) + ∑ b ∈ T, bfLoad I π b = volume I := by
    have := s.h_big_common_sum
    rw [show T = _ by rfl, Finset.sum_union hd]
    linarith only [this]
  apply at_least_three_common_of_violation (bins I π) (opt I) s.commonBins.card s.hBins.card s.bigBins.card
    (volume I) (∑ b ∈ s.bigBins, bfLoad I π b) (∑ b ∈ T, bfLoad I π b) hk s.hBins_card_le_opt hbad
  · have hc := s.classBins_card; omega
  · exact s.big_sum_load
  · exact hload'
  · exact hSum.le
  · exact volume_le_opt I

private theorem common_count_actual (hPairs : s.AdjacentClassPairs) (hLast : NoFitsAfterLast I π)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hH : 5 ≤ s.hBins.card)
    (τ : ℝ) (hOver : (17 / 10 : ℝ) * opt I + τ / 10 ≤ bins I π) :
    ((opt I : ℝ) + τ) / 2 < s.commonBins.card := by
  have hc := s.at_least_three_common_actual hk hbad hH
  have hl := s.common_big_subset_volume hPairs hLast s.commonBins Finset.subset_union_left
    (by simpa using hc)
  have hHf : (s.hBins.card : ℝ) / 2 ≤ ∑ b ∈ s.hBins, bfLoad I π b :=
    (sum_actual_load_gt_half_card I π s.hBins (by omega)).le
  apply regular_count_of_class_volume _ _ _ _ _ τ _ _ _ _ s.hBins_card_le_opt _ hOver
    s.big_sum_load hl hHf _ (volume_le_opt I)
  · have hc' := s.classBins_card; omega
  · have h := s.h_big_common_sum
    linarith only [h]

/-- Lemma 4.5(iv) on the actual regular/freaky partition. The remaining
external premise `opt≥7` is the separate small-OPT exclusion, not assumed
for arbitrary violations without that step. -/
theorem regular_count_actual (hN : s.NormalizedClassTrace)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (τ : ℝ) (hτ : 1 ≤ τ) (hOver : (17 / 10 : ℝ) * opt I + τ / 10 ≤ bins I π) :
    ((opt I : ℝ) + τ) / 2 < s.regularBins.card := by
  classical
  have hH := s.five_hBins_of_violation hk hbad
  have hPairs := hN.classPairs
  have hLast := noFitsAfterLast_of_laterRefusal hN.laterRefusal
  have hc := s.common_count_actual hPairs hLast hk hbad hH τ hOver
  by_cases hF : s.freakyBins.Nonempty
  · obtain ⟨F, hF⟩ := hF
    obtain ⟨G, hFG⟩ := (s.mem_freakyBins F).mp hF
    have hGN := s.competitor_regular hFG
    have hGC := s.regularBins_subset_common hGN
    have hFC := s.freakyBins_subset_common hF
    have hGF : G ≠ F := ne_of_lt hFG.2.2.2.1
    obtain ⟨hFcard, j₀, g₀, hd, _, _, _, _, hp⟩ := s.freakyCompetitor_witness hPairs hN.laterRefusal hFG
    let Δ := (1 / 2 : ℝ) - I.size (π j₀)
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr (s.d0_small _ hd)
    have hcNat : 5 ≤ s.commonBins.card := by
      have hk' : (7 : ℝ) ≤ opt I := by exact_mod_cast hk
      have hcReal : (4 : ℝ) < s.commonBins.card := by linarith only [hk', hτ, hc]
      exact_mod_cast hcReal
    have hCR : s.regularBins.card + 1 = s.commonBins.card := by
      simpa [s.freakyBins_eq_singleton hF] using s.regular_freaky_card
    let T := (s.commonBins.erase F).erase G
    have hG : G ∈ s.commonBins.erase F := Finset.mem_erase.mpr ⟨hGF, hGC⟩
    have hTC : T ⊆ s.commonBins := fun b hb => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hT : T.card = s.commonBins.card - 2 := by
      rw [show T = _ by rfl, Finset.card_erase_of_mem hG, Finset.card_erase_of_mem hFC]
      omega
    have hCount : bins I π = s.regularBins.card + 1 + s.hBins.card + s.bigBins.card := by
      have h := s.classBins_card
      omega
    have hRest := s.common_big_subset_volume hPairs hLast T (hTC.trans Finset.subset_union_left)
      (by rw [Finset.inter_eq_left.mpr hTC, hT]; omega)
    have hTreal : (T.card : ℝ) = (s.regularBins.card : ℝ) - 1 := by
      have ht : T.card + 1 = s.regularBins.card := by omega
      have hr : (T.card : ℝ) + 1 = s.regularBins.card := by exact_mod_cast ht
      linarith only [hr]
    have hRest' : (2 / 3 : ℝ) * ((s.regularBins.card : ℝ) - 1) ≤ ∑ b ∈ T, bfLoad I π b :=
      by simpa only [hTreal] using hRest.le
    have hFsum : (∑ b ∈ T, bfLoad I π b) + bfLoad I π G + bfLoad I π F = ∑ b ∈ s.commonBins, bfLoad I π b := by
      rw [show T = _ by rfl, Finset.sum_erase_add _ _ hG, Finset.sum_erase_add _ _ hFC]
    have hVol : (bfLoad I π F + bfLoad I π G) + (∑ b ∈ T, bfLoad I π b) +
        (∑ b ∈ s.hBins, bfLoad I π b) + (∑ b ∈ s.bigBins, bfLoad I π b) ≤ volume I := by
      linarith only [hFsum, s.h_big_common_sum]
    have hp' : (3 / 2 : ℝ) - Δ < bfLoad I π F + bfLoad I π G := by dsimp only [Δ]; linarith only [hp]
    exact freaky_regular_count_of_class_volume _ _ _ _ _ τ Δ _ _ _ _ _ hΔ (by omega) s.hBins_card_le_opt
      hCount hOver s.big_sum_load hp' hRest' (s.hBins_load_of_d0 hd) hVol (volume_le_opt I)
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hF
    simpa only [← s.regular_freaky_union, hz, Finset.union_empty] using hc

end BFAbsolute.DosaSgall.ClassSelection
