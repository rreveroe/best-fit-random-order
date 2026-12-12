import BFAbsolute.Head.DosaSgallClassCountsActual

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- Saturating the `opt`-row bound for the two H-classes identifies an
H-opener in every actual optimal row. All H-items then occur in those bins. -/
theorem h_opener_row_surjective (hs : s.hBins.card = opt I) :
    Function.Surjective (fun b : ↥s.hBins => s.assignment (π (binOpener I π b.val))) := by
  let f (b : ↥s.hBins) := s.assignment (π (binOpener I π b.val))
  have hf : Function.Injective f := by
    intro b c he
    have hi := s.hItem_unique_in_optRow (s.hBins_opener_isH b.property) (s.hBins_opener_isH c.property) he
    have hj : binOpener I π b.val = binOpener I π c.val := π.injective hi
    exact Subtype.ext (by simpa only [finalDest_binOpener] using congrArg (finalDest I π) hj)
  have hcard : Fintype.card ↥s.hBins = Fintype.card (Fin (opt I)) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hs
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).2

/-- Consequently no actual receipt outside the saturated H-family is an H-item. -/
theorem receipt_not_H_of_saturated (hs : s.hBins.card = opt I) (j : Fin I.n)
    (hn : finalDest I π j ∉ s.hBins) : ¬ IsHItem I.size s.d0 s.f1 (π j) := by
  intro hj
  obtain ⟨B, hB⟩ := s.h_opener_row_surjective hs (s.assignment (π j))
  have he := s.hItem_unique_in_optRow (s.hBins_opener_isH B.property) hj hB
  have hEq := congrArg (finalDest I π) (π.injective he)
  rw [finalDest_binOpener] at hEq
  exact hn (hEq ▸ B.property)

/-- The exact class/volume state in the seven-bin branch, with no use of the
printed unrestricted parity lemma. -/
theorem seven_shape_actual (hN : s.NormalizedClassTrace) (hk : opt I = 7)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) :
    bins I π = 12 ∧ s.hBins.card = 7 ∧ s.regularBins.card = 5 ∧ s.bigBins = ∅ ∧
    s.freakyBins = ∅ ∧ (∀ b ∈ s.hBins, bfLoad I π b < 2 / 3) ∧
    ∀ b c : Fin (bins I π), b ≠ c → bfLoad I π b + bfLoad I π c < 3 / 2 := by
  classical
  let T := s.commonBins ∪ s.bigBins
  have hSep : Disjoint s.hBins T := Finset.disjoint_union_right.mpr
    ⟨(Finset.disjoint_union_left.mp s.hBins_big_common_disjoint).1, s.hBins_big_disjoint⟩
  have hAll : s.hBins ∪ T = Finset.univ := by
    change s.hBins ∪ (s.commonBins ∪ s.bigBins) = _
    rw [Finset.union_comm s.commonBins s.bigBins, ← Finset.union_assoc, s.classBins_union]
  have hComp : Finset.univ \ T = s.hBins := by
    ext b
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hb, hn⟩
      rw [← hAll] at hb
      exact (Finset.mem_union.mp hb).resolve_right hn
    · intro hb
      exact ⟨Finset.mem_univ _, fun ht => Finset.disjoint_left.mp hSep hb ht⟩
  have hbadN : 12 ≤ bins I π := by rw [hk] at hbad; omega
  have hkN : 7 ≤ opt I := hk.ge
  have hOver := excess_of_violates_cap _ _ hbad
  have hR := s.regular_count_actual hN hkN hbad 1 le_rfl hOver
  have hRnat : 5 ≤ s.regularBins.card := by
    rw [hk] at hR
    norm_num at hR
    have h : 4 < s.regularBins.card := by exact_mod_cast hR
    omega
  have hHhi : (Finset.univ \ T).card ≤ 7 := by rw [hComp, ← hk]; exact s.hBins_card_le_opt
  have hHlo : 5 ≤ (Finset.univ \ T).card := by rw [hComp]; exact s.five_hBins_of_violation hkN hbad
  have hT : ∀ U ⊆ T, 3 ≤ (U ∩ s.regularBins).card →
      (2 / 3 : ℝ) * U.card < ∑ b ∈ U, load (stateAfter I π I.n) b.val :=
    s.regular_big_subset_volume hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
  obtain ⟨hC, hH, hL, hP⟩ := seven_violation_volume_restrictions I π hk hbadN T s.regularBins
    (s.regularBins_subset_common.trans Finset.subset_union_left) hRnat hHlo hHhi hT
  rw [hComp] at hH hL
  have hTotal := s.classBins_card
  have hc := s.regular_freaky_card
  have hReg : s.regularBins.card = 5 := by omega
  have hBig : s.bigBins = ∅ := by apply Finset.card_eq_zero.mp; omega
  have hFreak : s.freakyBins = ∅ := by apply Finset.card_eq_zero.mp; omega
  exact ⟨hC, hH, hReg, hBig, hFreak, hL, hP⟩

end BFAbsolute.DosaSgall.ClassSelection
