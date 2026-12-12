import BFAbsolute.Head.DosaSgallClassesWeight
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- With the strict two-tenths total lower bound at the residue, each
actual optimum row exceeds 1.6 and hence contains an H-item. It does not
say that the H-item opens a dedicated/huge-first bin. -/
theorem opt_rows_above_and_have_H_of_residue
    (hResidue : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10)
    (hW : (bins I π : ℝ) - 1 / 5 < ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b)
    (r : Fin (opt I)) :
    let A := Finset.univ.filter (fun a : Label I => s.assignment a = r)
    (8 / 5 < ∑ a ∈ A, itemWeight I.size s.d0 s.f1 a) ∧
      ∃ a ∈ A, IsHItem I.size s.d0 s.f1 a := by
  classical
  let A (r : Fin (opt I)) := Finset.univ.filter (fun a : Label I => s.assignment a = r)
  let w (r : Fin (opt I)) := ∑ a ∈ A r, itemWeight I.size s.d0 s.f1 a
  let R := (Finset.univ : Finset (Fin (opt I))).erase r
  have hWeights : (∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b) = ∑ j, w j := by
    rw [sum_bfWeight]
    exact (Finset.sum_fiberwise Finset.univ s.assignment (itemWeight I.size s.d0 s.f1)).symm
  have hRo : (R.card : ℝ) = (opt I : ℝ) - 1 := by
    simp only [R, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (opt_spec I).1, Nat.cast_one]
  have hu (j : Fin (opt I)) : w j ≤ 17 / 10 :=
    (row_weight_le I s.assignment s.feasible s.d0 s.f1 s.d0_small s.f1_huge s.f1_of_row j).1
  have hOthers : (∑ j ∈ R, w j) ≤ (17 / 10 : ℝ) * ((opt I : ℝ) - 1) := by
    have h := Finset.sum_le_sum (s := R) (fun j _ => hu j)
    simpa only [Finset.sum_const, nsmul_eq_mul, hRo, mul_comm] using h
  have hSum : (∑ j ∈ R, w j) + w r = ∑ j, w j := Finset.sum_erase_add _ _ (Finset.mem_univ r)
  have hR : (8 / 5 : ℝ) < w r := by linarith only [hW, hResidue, hWeights, hOthers, hSum]
  refine ⟨hR, ?_⟩
  by_contra! hn
  have hl := (row_weight_le I s.assignment s.feasible s.d0 s.f1 s.d0_small s.f1_huge s.f1_of_row r).2 hn
  change w r ≤ 3 / 2 at hl
  linarith only [hl, hR]

private theorem d0_not_receipt_outside_hBins {b : Fin (bins I π)} (hb : b ∉ s.hBins)
    {j : Fin I.n} (hj : j ∈ receipts I π b.val I.n) : s.d0 ≠ some (π j) := by
  intro h
  obtain ⟨c, i, hc, hi, he⟩ := s.hBins_contains_d0 h
  have hjc : j = i := π.injective he.symm
  have hic : i ∈ receipts I π c.val I.n := by rw [hi.1]; simp
  have hbc := (mem_receipts.mp hj).2.trans ((congrArg (destAt I π) hjc).trans (mem_receipts.mp hic).2.symm)
  have heq : b = c := Fin.ext hbc
  exact hb (heq.symm ▸ hc)

/-- If every actual H-label is in the dedicated/huge-first family, then
OPT-row coverage saturates that family's cardinality. This is a derived
statement with an explicit coverage premise, not its converse. -/
theorem hBins_saturated_of_H_coverage
    (hrow : ∀ r : Fin (opt I), ∃ a, s.assignment a = r ∧ IsHItem I.size s.d0 s.f1 a)
    (hcov : ∀ j : Fin I.n, IsHItem I.size s.d0 s.f1 (π j) → finalDest I π j ∈ s.hBins) :
    s.hBins.card = opt I := by
  classical
  let f (b : ↥s.hBins) := s.assignment (π (binOpener I π b.val))
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨a, ha, hH⟩ := hrow r
    let j := π.symm a
    have hj : π j = a := π.apply_symm_apply a
    let b := finalDest I π j
    have hb : b ∈ s.hBins := hcov j (hj.symm ▸ hH)
    have hs := s.hBins_opener_isH hb
    have hmem : j ∈ receipts I π b.val I.n := mem_receipts.mpr ⟨j.isLt, rfl⟩
    have he := s.hItem_unique_in_bfBin (binOpener_mem I π b) hmem hs (hj.symm ▸ hH)
    refine ⟨⟨b, hb⟩, ?_⟩
    change s.assignment (π (binOpener I π b)) = r
    rw [he, hj, ha]
  have hle := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  exact le_antisymm s.hBins_card_le_opt hle

/-- A genuine ordinary H-item buried in a big or common bin adds a full
three tenths to the capped charge for that bin. Unlike a small singleton,
this label is not `d₀`. The comparison uses the same actual receipts. -/
theorem internal_H_surplus (b : Fin (bins I π)) (hb : b ∉ s.hBins) (j : Fin I.n)
    (hj : j ∈ receipts I π b.val I.n) (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    (3 / 10 : ℝ) + (6 / 5) * bfLoad I π b +
      (∑ i ∈ receipts I π b.val I.n, bonusFloor (I.size (π i))) ≤ bfWeight I π s.d0 s.f1 b := by
  classical
  have hD := s.d0_not_receipt_outside_hBins hb hj
  rcases hH with hd | ⟨hh, hf⟩
  · exact (hD hd).elim
  let R := receipts I π b.val I.n
  have hbJ : modifiedBonus I.size s.d0 s.f1 (π j) = 2 / 5 := by
    unfold modifiedBonus
    rw [if_neg hD, if_neg hf, if_pos hh]
  have hfJ : bonusFloor (I.size (π j)) = 1 / 10 := by
    unfold bonusFloor
    rw [min_eq_left (by linarith only [hh]), max_eq_right (by norm_num)]
  have hRest := Finset.sum_le_sum (s := R.erase j) (fun i _ =>
    bonusFloor_le_modifiedBonus I.size s.d0 s.f1 (π i) (I.size_pos (π i)).le)
  have hfSum := Finset.sum_erase_add R (fun i => bonusFloor (I.size (π i))) hj
  have hbSum := Finset.sum_erase_add R (fun i => modifiedBonus I.size s.d0 s.f1 (π i)) hj
  have hWeight : bfWeight I π s.d0 s.f1 b = (6 / 5 : ℝ) * bfLoad I π b +
      ∑ i ∈ R, modifiedBonus I.size s.d0 s.f1 (π i) := by
    simp only [bfWeight, itemWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
      bfLoad, load_eq_sum_receipts I π _ I.n le_rfl, R]
  rw [hWeight]
  linarith only [hbJ, hfJ, hRest, hfSum, hbSum]

noncomputable def cappedBinWeight (b : Fin (bins I π)) : ℝ :=
  (6 / 5 : ℝ) * bfLoad I π b + ∑ j ∈ receipts I π b.val I.n, bonusFloor (I.size (π j))

theorem capped_weight_le (b : Fin (bins I π)) :
    cappedBinWeight (I := I) (π := π) b ≤ bfWeight I π s.d0 s.f1 b := by
  unfold cappedBinWeight bfLoad bfWeight itemWeight
  rw [load_eq_sum_receipts I π _ _ le_rfl, Finset.sum_add_distrib, Finset.mul_sum]
  apply add_le_add_left
  exact Finset.sum_le_sum (fun j _ => bonusFloor_le_modifiedBonus I.size s.d0 s.f1 _ (I.size_pos _).le)

/-- The ordinary H surplus has an exact accounting introduction into either
outside class: use its capped baseline, and pay only one internal H once. -/
theorem class_surplus_of_internal_H (T : Finset (Fin (bins I π))) (b : Fin (bins I π))
    (hb : b ∈ T) (hOutside : b ∉ s.hBins) (j : Fin I.n) (hj : j ∈ receipts I π b.val I.n)
    (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    (3 / 10 : ℝ) + ∑ c ∈ T, cappedBinWeight (I := I) (π := π) c ≤ ∑ c ∈ T, bfWeight I π s.d0 s.f1 c := by
  classical
  have hRest := Finset.sum_le_sum (s := T.erase b) (fun c _ => s.capped_weight_le c)
  have hF := Finset.sum_erase_add T (fun c => cappedBinWeight (I := I) (π := π) c) hb
  have hW := Finset.sum_erase_add T (bfWeight I π s.d0 s.f1) hb
  have hB := s.internal_H_surplus b hOutside j hj hH
  have hB' : (3 / 10 : ℝ) + cappedBinWeight (I := I) (π := π) b ≤ bfWeight I π s.d0 s.f1 b := by
    unfold cappedBinWeight
    linarith only [hB]
  linarith only [hRest, hF, hW, hB']

/-- A capped common charge plus an internal H pays the strict final tenth.
This reduction makes clear why the common charge cannot use the surplus
itself as part of its baseline. -/
theorem cap_of_capped_common_with_internal_H (hBase : (s.commonBins.card : ℝ) - 1 / 5 ≤
    ∑ c ∈ s.commonBins, cappedBinWeight (I := I) (π := π) c)
    (hOut : (s.hBins.card : ℝ) ≤ ∑ c ∈ s.hBins, bfWeight I π s.d0 s.f1 c)
    (b : Fin (bins I π)) (hb : b ∈ s.commonBins) (j : Fin I.n)
    (hj : j ∈ receipts I π b.val I.n) (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hNo : b ∉ s.hBins := fun h => Finset.disjoint_left.mp s.hBins_big_common_disjoint
    (Finset.mem_union_left _ h) hb
  have hExtra := s.class_surplus_of_internal_H s.commonBins b hb hNo j hj hH
  have hcard : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = (bins I π : ℝ) := by
    exact_mod_cast s.classBins_card
  apply cap_of_strict_weight (bins I π) (opt I) (∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b) _ s.bins_weight_le_opt
  linarith only [hExtra, hBase, hOut, s.bigBins_weight, s.classBins_sum_weight, hcard]

/-- An internal H in a big bin closes the residue without a capped
common baseline, since the big baseline uses only the actual load. -/
theorem cap_of_big_with_internal_H (hBase : (s.commonBins.card : ℝ) - 1 / 5 ≤
    ∑ c ∈ s.commonBins, bfWeight I π s.d0 s.f1 c)
    (hOut : (s.hBins.card : ℝ) ≤ ∑ c ∈ s.hBins, bfWeight I π s.d0 s.f1 c)
    (b : Fin (bins I π)) (hb : b ∈ s.bigBins) (j : Fin I.n)
    (hj : j ∈ receipts I π b.val I.n) (hH : IsHItem I.size s.d0 s.f1 (π j)) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hNo : b ∉ s.hBins := fun h => Finset.disjoint_left.mp s.hBins_big_disjoint h hb
  have hExtra := s.class_surplus_of_internal_H s.bigBins b hb hNo j hj hH
  have hBig (c : Fin (bins I π)) (hc : c ∈ s.bigBins) :
      1 ≤ cappedBinWeight (I := I) (π := π) c := by
    have hl := ((s.mem_bigBins c).mp hc).2.2
    have hb : 0 ≤ ∑ j ∈ receipts I π c.val I.n, bonusFloor (I.size (π j)) :=
      Finset.sum_nonneg (fun i _ => bonusFloor_nonneg _)
    unfold cappedBinWeight
    linarith only [hl, hb]
  have hSum : (s.bigBins.card : ℝ) ≤ ∑ c ∈ s.bigBins, cappedBinWeight (I := I) (π := π) c := by
    have h := Finset.sum_le_sum hBig
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hcard : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = (bins I π : ℝ) := by
    exact_mod_cast s.classBins_card
  apply cap_of_strict_weight (bins I π) (opt I) (∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b) _ s.bins_weight_le_opt
  linarith only [hExtra, hSum, hOut, s.classBins_sum_weight, hBase, hcard]

/-- Every violating class trace with the capped common baseline and the
strict overall residue bound has all its H-items in the counted family.
In particular equality of H-bin count and OPT follows, without assuming
that an arbitrary ordinary huge item is itself a bin opener. -/
theorem saturated_of_capped_residue (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hRes : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10)
    (hW : (bins I π : ℝ) - 1 / 5 < ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b)
    (hBase : (s.commonBins.card : ℝ) - 1 / 5 ≤
      ∑ c ∈ s.commonBins, cappedBinWeight (I := I) (π := π) c)
    (hOut : (s.hBins.card : ℝ) ≤ ∑ c ∈ s.hBins, bfWeight I π s.d0 s.f1 c) :
    s.hBins.card = opt I := by
  refine s.hBins_saturated_of_H_coverage (fun r => ?_) (fun j hj => ?_)
  · obtain ⟨a, ha, hH⟩ := (s.opt_rows_above_and_have_H_of_residue hRes hW r).2
    exact ⟨a, (Finset.mem_filter.mp ha).2, hH⟩
  · by_contra! h
    let b := finalDest I π j
    have hAll : b ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := by rw [s.classBins_union]; exact Finset.mem_univ _
    have hRec : j ∈ receipts I π b.val I.n := mem_receipts.mpr ⟨j.isLt, rfl⟩
    rcases Finset.mem_union.mp hAll with hHC | hC
    · rcases Finset.mem_union.mp hHC with hH | hB
      · exact h hH
      · have hCommon : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ c ∈ s.commonBins, bfWeight I π s.d0 s.f1 c :=
          hBase.trans (Finset.sum_le_sum (fun c _ => s.capped_weight_le c))
        exact hbad (s.cap_of_big_with_internal_H hCommon hOut b hB j hRec hj)
    · exact hbad (s.cap_of_capped_common_with_internal_H hBase hOut b hC j hRec hj)

end BFAbsolute.DosaSgall.ClassSelection
