import BFAbsolute.Head.DosaSgallClassesWeightSpliceD3
import BFAbsolute.Head.DosaSgallResidueH
import BFAbsolute.Head.DosaSgallStructureTerminalRank

/-! Use a certified internal H surplus without spending that bonus in the
common baseline. This is separate from the two-tenths comparison. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem h_payment_of_violation (hk : 8 ≤ opt I) (hb : ¬ bins I π ≤ (17 * opt I) / 10) :
    (s.hBins.card : ℝ) ≤ ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  have h := s.five_hBins_of_violation (by omega) hb
  cases hd : s.d0 with
  | none => simpa only [hd] using (s.hBins_weight_no_d0 hd (Finset.card_pos.mp (by omega))).le
  | some a => simpa only [hd] using (s.hBins_weight_of_d0 hd (by omega)).le

private theorem cap_of_floor_common_with_H
    (hBase : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ c ∈ s.commonBins, floorBinWeight c)
    (hOut : (s.hBins.card : ℝ) ≤ ∑ c ∈ s.hBins, bfWeight I π s.d0 s.f1 c)
    (b : Fin (bins I π)) (hb : b ∈ s.commonBins) (j : Fin I.n)
    (hj : j ∈ receipts I π b.val I.n) (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  have hno : s.d0 ≠ some (π j) := by
    intro hd
    obtain ⟨B, a, hB, ha, haj⟩ := s.hBins_contains_d0 hd
    have he := π.injective haj
    subst a
    have hmem : j ∈ receipts I π B.val I.n := by simp [ha.1]
    have hBb : B = b := Fin.ext ((mem_receipts.mp hmem).2.trans (mem_receipts.mp hj).2.symm)
    exact Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ (hBb ▸ hB)) hb
  obtain ⟨hs, hf⟩ := hH.resolve_left hno
  let R := receipts I π b.val I.n
  let low (i : Fin I.n) := bonusFloor (I.size (π i))
  let high (i : Fin I.n) := modifiedBonus I.size s.d0 s.f1 (π i)
  have hlo : low j = 1 / 10 := by
    unfold low bonusFloor
    rw [min_eq_left (by linarith only [hs]), max_eq_right (by norm_num)]
  have hhi : high j = 2 / 5 := by
    unfold high modifiedBonus
    rw [if_neg hno, if_neg hf, if_pos hs]
  have hlowSum := Finset.sum_erase_add R low hj
  have hhighSum := Finset.sum_erase_add R high hj
  have hRest := Finset.sum_le_sum (s := R.erase j) (fun i _ =>
    bonusFloor_le_modifiedBonus I.size s.d0 s.f1 (π i) (I.size_pos (π i)).le)
  change (∑ i ∈ R.erase j, low i) ≤ ∑ i ∈ R.erase j, high i at hRest
  have hplus : (3 / 10 : ℝ) + floorBinWeight b ≤ bfWeight I π s.d0 s.f1 b := by
    rw [floorBinWeight_eq, s.bin_weight_eq_scaled_bonus b]
    change _ + ((6 / 5) * bfLoad I π b + ∑ i ∈ R, low i) ≤ _ + ∑ i ∈ R, high i
    linarith only [hlo, hhi, hlowSum, hhighSum, hRest]
  have hMono (c : Fin (bins I π)) : floorBinWeight c ≤ bfWeight I π s.d0 s.f1 c := by
    rw [floorBinWeight_eq, s.bin_weight_eq_scaled_bonus c]
    apply add_le_add_left
    exact Finset.sum_le_sum (fun i _ => bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le)
  have hrest := Finset.sum_le_sum (s := s.commonBins.erase b) (fun c _ => hMono c)
  have hFloor := Finset.sum_erase_add s.commonBins floorBinWeight hb
  have hWeight := Finset.sum_erase_add s.commonBins (bfWeight I π s.d0 s.f1) hb
  have hcount : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  apply cap_of_strict_weight (bins I π) (opt I) (∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b) _ s.bins_weight_le_opt
  linarith only [hBase, hOut, hplus, hrest, hFloor, hWeight, hcount, s.bigBins_weight, s.classBins_sum_weight]

/-- The residue branch with a buried H-item in a regular common bin is
excluded, including terminal-light chains. The surplus is three tenths
beyond the capped baseline, not a consequence of the two-tenths estimate. -/
theorem cap_regular_of_internal_H_actual (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) (hF : s.freakyBins = ∅) {b : Fin (bins I π)} (hb : b ∈ s.commonBins)
    {j : Fin I.n} (hj : j ∈ receipts I π b.val I.n) (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    bins I π ≤ (17 * opt I) / 10 := by
  by_contra hbad
  exact hbad (s.cap_of_floor_common_with_H (s.capped_common_regular_actual hN hk hbad hF)
    (s.h_payment_of_violation hk hbad) b hb j hj hH)

/-- The same separate surplus applies in the large-freaky terminal-light
branch, using the certified singleton reservation and capped local payment. -/
theorem cap_freaky_terminal_of_internal_H_actual (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) {n : ℕ} (hc : s.regularBins.card = n + 1) {F : Fin (bins I π)}
    (hF : F ∈ s.freakyBins) (hFl : 2 / 3 ≤ bfLoad I π F)
    (hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3)
    {b : Fin (bins I π)} (hb : b ∈ s.commonBins) {j : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    bins I π ≤ (17 * opt I) / 10 := by
  by_contra hbad
  exact hbad (s.cap_of_floor_common_with_H (s.capped_common_freaky_terminal_actual hN hk hbad hc hF hFl hl)
    (s.h_payment_of_violation hk hbad) b hb j hj hH)

/-- Every surviving actual normalized violation with `OPT ≥ 8` saturates the
counted H-family. The residue equation and the strict weight bound are
conclusions of Proposition 4.12, not additional premises. A light freaky
bin is excluded by the separate actual light-freaky cap. -/
theorem hBins_card_eq_opt_of_normalized_large_violation (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) : s.hBins.card = opt I := by
  obtain ⟨hW, hU⟩ := s.classified_weight_of_normalized_violation hN hk hbad
  obtain ⟨hres, _⟩ := s.classified_residual_of_weight hbad hW hU
  have hre : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10 := by
    have hr : (10 : ℝ) * (bins I π : ℝ) = 17 * (opt I : ℝ) + 1 := by exact_mod_cast hres
    linarith only [hr]
  have hw : (bins I π : ℝ) - 1 / 5 < ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b := by
    rw [sum_bfWeight]
    exact hW
  have hbase : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, cappedBinWeight (I := I) (π := π) b := by
    change (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight b
    by_cases hF : s.freakyBins.Nonempty
    · obtain ⟨F, hF⟩ := hF
      have hFl : 2 / 3 ≤ bfLoad I π F := le_of_not_gt
        (fun h => hbad (s.tr_cap_light_freaky hN (by omega) hbad hF h))
      exact s.capped_common_freaky_large_actual hN hk hbad hF hFl
    · exact s.capped_common_regular_actual hN hk hbad (Finset.not_nonempty_iff_eq_empty.mp hF)
  exact s.saturated_of_capped_residue hbad hre hw hbase (s.h_payment_of_violation hk hbad)

end BFAbsolute.DosaSgall.ClassSelection
