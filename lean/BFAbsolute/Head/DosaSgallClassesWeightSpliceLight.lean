import BFAbsolute.Head.DosaSgallClassesWeightSplice

/-! Proposition 4.12's light freaky-bin case, separate from the E.2
residue-seven local splice. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem tenth_le_paid_bonus {j : Fin I.n} (hj : 1 / 3 ≤ I.size (π j)) :
    1 / 10 ≤ modifiedBonus I.size s.d0 s.f1 (π j) := by
  apply le_trans _ (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  unfold bonusFloor
  rw [min_eq_left (by linarith)]
  exact le_max_right _ _

private theorem bin_bonus_ge_receipt {b : Fin (bins I π)} {j : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) : modifiedBonus I.size s.d0 s.f1 (π j) ≤
      ∑ i ∈ receipts I π b.val I.n, modifiedBonus I.size s.d0 s.f1 (π i) :=
  Finset.single_le_sum (fun i _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le)) hj

private theorem pair_sum_le {α : Type*} [DecidableEq α] {T : Finset α} {a b : α}
    (w : α → ℝ) (hn : ∀ c, 0 ≤ w c) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    w a + w b ≤ ∑ c ∈ T, w c := by
  have hsub : {a, b} ⊆ T := by simp [Finset.insert_subset_iff, ha, hb]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun c _ _ => hn c)
  rwa [Finset.sum_pair hab] at hh

private theorem weight_gt_one_of_opening_refusals_from_light (h : s.AdjacentClassPairs)
    {F b : Fin (bins I π)} (hF : F ∈ s.commonBins) (hb : b ∈ s.regularBins) (hFb : F < b)
    (hl : bfLoad I π F < 2 / 3) : 1 < bfWeight I π s.d0 s.f1 b := by
  obtain ⟨c, d, he⟩ := s.d1Edge_of_common_regular h hF hb hFb
  have hm := d1_opening_nonsmall he
  have hc : 1 / 3 < I.size (π c) := by linarith [(d1_medium_refusal he hm.1).2]
  have hd : 1 / 3 < I.size (π d) := by linarith [(d1_medium_refusal he hm.2).2]
  have hcd : c ≠ d := by have := he.pair.adjacent; intro h'; rw [h'] at this; omega
  have hcm := (Finset.mem_filter.mp hm.1).1
  have hdm := (Finset.mem_filter.mp hm.2).1
  have hsize := pair_sum_le (fun j => I.size (π j)) (fun j => (I.size_pos (π j)).le) hcm hdm hcd
  rw [← load_eq_sum_receipts I π _ _ le_rfl] at hsize
  change _ ≤ bfLoad I π b at hsize
  have hbonus := pair_sum_le (fun j => modifiedBonus I.size s.d0 s.f1 (π j))
    (fun j => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
    hcm hdm hcd
  rw [s.bin_weight_eq_scaled_bonus b]
  linarith only [hsize, hbonus, hc, hd, s.tenth_le_paid_bonus hc.le, s.tenth_le_paid_bonus hd.le]

private theorem load_plus_later_receipt {b : Fin (bins I π)} {j k : Fin I.n}
    (hjk : j < k) (hk : finalDest I π k = b) :
    load (stateAfter I π j.val) b.val + I.size (π k) ≤ bfLoad I π b := by
  classical
  have hkn : k ∉ receipts I π b.val j.val := fun h => (not_lt_of_ge hjk.le) (mem_receipts.mp h).1
  have hsub : insert k (receipts I π b.val j.val) ⊆ receipts I π b.val I.n := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨mem_receipts.mpr ⟨k.isLt, (congrArg Fin.val hk).symm⟩,
      fun l hl => mem_receipts.mpr ⟨l.isLt, (mem_receipts.mp hl).2⟩⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => I.size (π i)) hsub
    (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_insert hkn, ← load_eq_sum_receipts I π _ _ j.isLt.le,
    ← load_eq_sum_receipts I π _ _ le_rfl, add_comm] at hs
  exact hs

/-- A light freaky bin and its actual competitor jointly pay strictly more
than 1.8. This uses bonuses already in the two bins, not a second copy of
the freaky reservation. -/
theorem light_freaky_pair_weight (h : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {F G : Fin (bins I π)} (hFG : s.FreakyCompetitor F G) (hl : bfLoad I π F < 2 / 3) :
    (9 / 5 : ℝ) < bfWeight I π s.d0 s.f1 G + bfWeight I π s.d0 s.f1 F := by
  obtain ⟨hf, _, g, _, ht, hg, _, hgf, _⟩ := s.freakyCompetitor_witness h hv hFG
  let j := binOpener I π F
  have hjs : 1 / 2 < I.size (π j) := s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hFG.1)
  have hjm := binOpener_mem I π F
  have hjle : I.size (π j) ≤ bfLoad I π F := bfLoad_ge_receipt hjm
  obtain ⟨hnew, hlen⟩ := binOpener_opens I π F
  let k : Fin (stateAfter I π j.val).length := ⟨G.val, hlen.symm ▸ hFG.2.2.2.1⟩
  have hbefore : 1 < load (stateAfter I π j.val) G.val + I.size (π j) := by
    rw [load_eq_get _ k]
    exact (target_eq_none_iff _ _).mp hnew k
  have hGload := load_plus_later_receipt (binOpener_lt_binSecond I π F hf |>.trans ht) hg
  have hgs : 1 / 3 < I.size (π g) := by linarith only [hgf, hl]
  have hgm : g ∈ receipts I π G.val I.n := mem_receipts.mpr ⟨g.isLt, (congrArg Fin.val hg).symm⟩
  rw [s.bin_weight_eq_scaled_bonus G, s.bin_weight_eq_scaled_bonus F]
  linarith only [hbefore, hjle, hl, hgf, hGload, s.bin_bonus_ge_receipt hjm,
    s.bin_bonus_ge_receipt hgm, s.tenth_le_paid_bonus (by linarith only [hjs] : 1 / 3 ≤ I.size (π j)),
    s.tenth_le_paid_bonus hgs.le]

/-- In the light freaky case only `G` can precede `F`. The remaining regular
bins each pay one, while the actual pair pays strictly more than 1.8. -/
theorem common_weight_light_freaky (h : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (hl : bfLoad I π F < 2 / 3) :
    (s.commonBins.card : ℝ) - 1 / 5 < ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b := by
  obtain ⟨G, hg⟩ := (s.mem_freakyBins F).mp hF
  have hG := s.competitor_regular hg
  let R := s.regularBins.erase G
  have hafter (b : Fin (bins I π)) (hb : b ∈ R) : F < b := by
    obtain ⟨hbG, hbr⟩ := Finset.mem_erase.mp hb
    have hbc := s.regularBins_subset_common hbr
    have hbF : b ≠ F := fun he => (Finset.mem_sdiff.mp hbr).2 (he.symm ▸ hF)
    apply lt_of_le_of_ne _ hbF.symm
    by_contra! hbf
    rcases lt_or_gt_of_ne hbG with hbg | hgb
    · linarith only [hl, (s.freaky_bin_two_predecessors h hv hF hbc hg.2.2.1 hbg hg.2.2.2.1).1]
    · linarith only [hl, (s.freaky_bin_two_predecessors h hv hF hg.2.2.1 hbc hgb hbf).1]
  have hrest : (R.card : ℝ) ≤ ∑ b ∈ R, bfWeight I π s.d0 s.f1 b := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := R)
      (fun b hb => (s.weight_gt_one_of_opening_refusals_from_light h hg.2.1
        (Finset.mem_of_mem_erase hb) (hafter b hb) hl).le)
  have hp := s.light_freaky_pair_weight h hv hg hl
  have hcardNat : R.card + 2 = s.commonBins.card := by
    have ht := s.regular_freaky_card
    rw [s.freakyBins_eq_singleton hF, Finset.card_singleton] at ht
    have he := Finset.card_erase_add_one hG
    change R.card + 1 = s.regularBins.card at he
    omega
  have hcard : (R.card : ℝ) + 2 = s.commonBins.card := by exact_mod_cast hcardNat
  have hsum : (∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) =
      (∑ b ∈ R, bfWeight I π s.d0 s.f1 b) + bfWeight I π s.d0 s.f1 G + bfWeight I π s.d0 s.f1 F := by
    rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint,
      s.freakyBins_eq_singleton hF, Finset.sum_singleton, ← Finset.sum_erase_add _ _ hG]
  linarith only [hcard, hsum, hrest, hp]

/-- Proposition 4.12, light freaky bin. No assumption about the terminal
regular load or the D.2 coefficient is needed in this branch. -/
theorem classified_weight_freaky_light (h : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (hl : bfLoad I π F < 2 / 3) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) :=
  s.classified_weight_of_common (by have := s.five_hBins_of_adjacent_violation h hk hbad; omega)
    (s.common_weight_light_freaky h hv hF hl).le

end ClassSelection
end BFAbsolute.DosaSgall
