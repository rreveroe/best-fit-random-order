import BFAbsolute.Head.DosaSgallOpeningPairCharge
import BFAbsolute.Head.DosaSgallClassCountsActual

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- Both opening receipts of a later actual regular bin refuse an earlier
common bin, including the special regular opener when it is huge. The load
estimate then uses only the pair's sizes. -/
theorem load_before_light_pair (hN : s.NormalizedClassTrace) {a b : Fin (bins I π)}
    (ha : a ∈ s.commonBins) (hb : b ∈ s.regularBins) (hab : a < b)
    (hcard : (receipts I π b.val I.n).card ≠ 1) {x : ℝ}
    (hPair : I.size (π (binOpener I π b)) + I.size (π (binSecond I π b hcard)) = 2 / 3 - 2 * x) :
    2 / 3 + x < bfLoad I π a := by
  let c := binOpener I π b
  let d := binSecond I π b hcard
  have hp := s.adjacentPair_of_classPairs hN.classPairs b hcard
  have ho : IsOpenAt I π a c := by unfold IsOpenAt c; rwa [(binOpener_opens I π b).2]
  have e : D1Edge I π a b c d :=
    ⟨hp, ho, s.regular_opening_refusal_branch ha hb hab hcard, ((s.mem_commonBins a).mp ha).2.2,
      ((s.mem_commonBins b).mp (s.regularBins_subset_common hb)).2.2⟩
  exact prior_load_of_light_opening_pair e hPair

/-- At the large residue, the last regular opening pair has size greater
than half even if the bin is later refilled. If the pair were lighter,
all earlier regular bins would already have load above three quarters;
so would all big bins, and the other classes can lose at most half a bin
relative to the three-quarters volume baseline. -/
theorem terminal_opening_pair_gt_half (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (b : Fin (bins I π)) (hb : b ∈ s.regularBins) (hlast : ∀ a ∈ s.regularBins, a ≤ b)
    (hcard : (receipts I π b.val I.n).card ≠ 1) :
    1 / 2 < I.size (π (binOpener I π b)) + I.size (π (binSecond I π b hcard)) := by
  classical
  by_contra! hPair
  let q : ℝ := I.size (π (binOpener I π b)) + I.size (π (binSecond I π b hcard))
  let x : ℝ := (2 / 3 - q) / 2
  have hPairEq : q = 2 / 3 - 2 * x := by dsimp only [x]; ring
  have hx : (1 / 12 : ℝ) ≤ x := by dsimp only [x]; linarith only [hPair]
  let T := (s.regularBins.erase b) ∪ s.bigBins
  let U := Finset.univ \ T
  have hRbig : Disjoint s.regularBins s.bigBins := by
    have h := (Finset.disjoint_union_left.mp s.hBins_big_common_disjoint).2.symm
    exact h.mono_left s.regularBins_subset_common
  have hTb : Disjoint (s.regularBins.erase b) s.bigBins :=
    hRbig.mono_left (Finset.erase_subset _ _)
  have ht : T.card = (s.regularBins.card - 1) + s.bigBins.card := by
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hTb, Finset.card_erase_of_mem hb]
  have hU : U.card + T.card = bins I π := by
    simpa only [U, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hH : 5 ≤ s.hBins.card := s.five_hBins_of_violation (by omega) hbad
  have hCard := s.classBins_card
  have hr := s.regular_freaky_card
  have hF := s.freakyBins_card_le_one
  have hRpos : 0 < s.regularBins.card := Finset.card_pos.mpr ⟨b, hb⟩
  have huLO : 2 ≤ U.card := by omega
  have huHI : U.card ≤ opt I + 2 := by have := s.hBins_card_le_opt; omega
  have hTload (a : Fin (bins I π)) (ha : a ∈ T) :
      (3 / 4 : ℝ) ≤ load (stateAfter I π I.n) a.val := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨hne, ha⟩ := Finset.mem_erase.mp h
      have hab : a < b := lt_of_le_of_ne (hlast a ha) hne
      have h := s.load_before_light_pair hN (s.regularBins_subset_common ha) hb hab hcard hPairEq
      change (3 / 4 : ℝ) ≤ bfLoad I π a
      linarith only [hx, h]
    · have h := ((s.mem_bigBins a).mp h).2.2
      exact (by norm_num : (3 / 4 : ℝ) ≤ 5 / 6).trans h
  have hTsum : (3 / 4 : ℝ) * T.card ≤ ∑ a ∈ T, load (stateAfter I π I.n) a.val := by
    have h := Finset.sum_le_sum hTload
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  have hUsum := sum_actual_load_gt_half_card I π U huLO
  have hcardR : (U.card : ℝ) + (T.card : ℝ) = (bins I π : ℝ) := by exact_mod_cast hU
  have hUR : (U.card : ℝ) ≤ (opt I : ℝ) + 2 := by exact_mod_cast huHI
  have hs := Finset.sum_sdiff (s₁ := T) (s₂ := (Finset.univ : Finset (Fin (bins I π))))
    (Finset.subset_univ T) (f := fun b => load (stateAfter I π I.n) b.val)
  have hSum : (∑ a ∈ U, load (stateAfter I π I.n) a.val) +
      (∑ a ∈ T, load (stateAfter I π I.n) a.val) = volume I := hs.trans (sum_all_final_loads I π)
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  linarith only [hcardR, hUR, hSum, hTsum, hUsum, hkR, volume_le_opt I, excess_of_violates_cap _ _ hbad]

end BFAbsolute.DosaSgall.ClassSelection
