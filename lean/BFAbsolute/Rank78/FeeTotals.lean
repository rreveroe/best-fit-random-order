import BFAbsolute.Rank78.FeeLocal
import BFAbsolute.Rank78.FeeCounts

namespace BFAbsolute.Rank78

open BFShared

noncomputable section

private theorem fee_le_categories {x s : ℝ} (hx : IsMarked x) (hthird : 1/3 < x) :
    fee x s ≤ (if 1/2 < s ∧ 1-x < s then cutWidth x else 0) +
      (if (1/4 < s ∧ s ≤ 1/2) ∧ s < x then min (cutWidth x) 1 else 0) +
      (if (1/4 < s ∧ s ≤ 1/2) ∧ x ≤ s then max 0 (1-cutWidth x) else 0) := by
  have hmode : feeMode x ≠ .small := by
    unfold feeMode
    rw [if_neg (not_le_of_gt hthird)]
    split <;> decide
  have hwidth : 0 ≤ cutWidth x := by unfold cutWidth; linarith only [hx.1]
  by_cases hbig : 1/2 < s
  · have hm : ¬ (1/4 < s ∧ s ≤ 1/2) := fun h => (not_le_of_gt hbig) h.2
    by_cases hclear : 1-x < s
    · rw [fee, if_pos hbig, if_pos hclear, if_pos ⟨hbig,hclear⟩]
      simpa only [hm, false_and, if_false, add_zero] using shortfall_le_width hx hclear.le
    · rw [fee, if_pos hbig, if_neg hclear, if_neg (fun h => hclear h.2)]
      simp only [hm, false_and, if_false, add_zero, le_refl]
  have hhalf := le_of_not_gt hbig
  by_cases hmarked : 1/4 < s
  · rw [fee, if_neg hbig, if_pos hmarked, if_neg hmode, ordinaryBonus]
    simp only [hbig, false_and, if_false, zero_add, hmarked, hhalf, true_and]
    by_cases hw : s < x
    · rw [if_pos hw, if_neg (not_le_of_gt hw), add_zero]
      apply min_le_min_left
      exact max_le (by norm_num) (by linarith only [hmarked])
    · rw [if_neg hw, if_pos (le_of_not_gt hw), zero_add]
      apply (min_le_right _ _).trans
      apply max_le_max le_rfl
      unfold cutWidth
      linarith only [le_of_not_gt hw]
  · rw [fee, if_neg hbig, if_neg hmarked, if_neg (fun h => hbig h.1)]
    have hm : ¬ (1/4 < s ∧ s ≤ 1/2) := fun h => hmarked h.1
    simp only [hm, false_and, if_false, add_zero, le_refl]

private theorem total_fee_categories (I : Instance) {x : ℝ} (hx : IsMarked x) (hthird : 1/3 < x) :
    (∑ a : Label I, fee x (I.size a)) ≤ (feeLarge I x Finset.univ).card * cutWidth x +
      (feeWeak I x Finset.univ).card * min (cutWidth x) 1 +
      (feeNonweak I x Finset.univ).card * max 0 (1-cutWidth x) := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Label I)))
    (fun a _ => fee_le_categories (s := I.size a) hx hthird)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_filter, feeLarge, feeWeak, feeNonweak,
    Finset.sum_const, nsmul_eq_mul] using hh

/-- Offline budget of mode 1, assuming the number of strictly smaller
marks is at most `j`. This bound does not depend on the cut or its time. -/
theorem total_fee_middle (I : Instance) {x : ℝ} (hx : IsMarked x)
    (hthird : 1/3 < x) (hmiddle : x ≤ 3/8) {j : ℕ} (hjk : j ≤ opt I)
    (hweak : (feeWeak I x Finset.univ).card ≤ j) :
    (∑ a : Label I, fee x (I.size a)) ≤ ((opt I : ℝ) + 5*j)/3 + D I := by
  let c := cutWidth x
  have h0 : 0 ≤ c := by dsimp [c, cutWidth]; linarith only [hx.1]
  have h1 : c ≤ 1 := by dsimp [c, cutWidth]; linarith only [hmiddle]
  have h2 : (2:ℝ)/3 ≤ c := by dsimp [c, cutWidth]; linarith only [hthird]
  have hl := (optimal_fee_counts I hthird).1
  have hn := (optimal_fee_counts I hthird).2
  have hlR : ((feeLarge I x Finset.univ).card : ℝ) ≤ j + D I := by exact_mod_cast (show _ ≤ j + D I by omega)
  have hwR : ((feeWeak I x Finset.univ).card : ℝ) ≤ j := by exact_mod_cast hweak
  have hnR : ((feeNonweak I x Finset.univ).card : ℝ) ≤ (opt I : ℝ) + j + D I := by
    exact_mod_cast (show _ ≤ opt I + j + D I by omega)
  have h := total_fee_categories I hx hthird
  change _ ≤ _ * c + _ * min c 1 + _ * max 0 (1-c) at h
  rw [min_eq_left h1, max_eq_right (sub_nonneg.mpr h1)] at h
  have ha := mul_le_mul_of_nonneg_right hlR h0
  have hb := mul_le_mul_of_nonneg_right hwR h0
  have hc := mul_le_mul_of_nonneg_right hnR (sub_nonneg.mpr h1)
  have hjR : (j : ℝ) ≤ opt I := by exact_mod_cast hjk
  have hh := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hjR)
  nlinarith only [h,ha,hb,hc,hh]

/-- Offline budget of mode 2: the nonweak marked labels contribute zero. -/
theorem total_fee_large (I : Instance) {x : ℝ} (hx : IsMarked x) (hx' : 3/8 ≤ x)
    {j : ℕ} (hweak : (feeWeak I x Finset.univ).card ≤ j) :
    (∑ a : Label I, fee x (I.size a)) ≤ 3*(j : ℝ) + 2*D I := by
  have hthird : 1/3 < x := by linarith only [hx']
  let c := cutWidth x
  have h1 : 1 ≤ c := by dsimp [c, cutWidth]; linarith only [hx']
  have h2 : c ≤ 2 := by dsimp [c, cutWidth]; linarith only [hx.2]
  have hl := (optimal_fee_counts I hthird).1
  have hlR : ((feeLarge I x Finset.univ).card : ℝ) ≤ j + D I := by exact_mod_cast (show _ ≤ j+D I by omega)
  have hwR : ((feeWeak I x Finset.univ).card : ℝ) ≤ j := by exact_mod_cast hweak
  have h := total_fee_categories I hx hthird
  change _ ≤ _ * c + _ * min c 1 + _ * max 0 (1-c) at h
  rw [min_eq_right h1, max_eq_left (sub_nonpos.mpr h1), mul_zero, add_zero, mul_one] at h
  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((feeLarge I x Finset.univ).card : ℝ) from Nat.cast_nonneg _)
  linarith only [h,hm,hlR,hwR]

end

end BFAbsolute.Rank78
