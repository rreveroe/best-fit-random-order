import BFAbsolute.Head.ThirdCut
import BFAbsolute.Prefix.RowFill

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
open scoped BigOperators

local notation "pos" => BFAbsolute.Prefix.posPart

/-- Raw signed increments at third price. -/
noncomputable def thirdRaw (I : Instance) (i : Label I) : ℝ :=
  (3 / 2 : ℝ) * I.size i - price (1 / 3) (I.size i)

private theorem thirdRaw_sum (I : Instance) :
    (∑ i, thirdRaw I i) = (3 / 2 : ℝ) * volume I - totalPrice I (1 / 3) := by
  simp only [thirdRaw, Finset.sum_sub_distrib, ← Finset.mul_sum, volume, totalPrice]

private theorem thirdRaw_floor (I : Instance) (i : Label I) : -(1 / 4 : ℝ) < thirdRaw I i := by
  by_cases hd : I.size i ≤ 1 / 3
  · rw [thirdRaw, price, priceUnits, if_pos hd]
    push_cast
    linarith only [I.size_pos i]
  · by_cases hm : I.size i ≤ 1 / 2
    · rw [thirdRaw, price, priceUnits, if_neg hd, if_pos hm]
      push_cast
      linarith only [not_le.mp hd]
    · rw [thirdRaw, price, priceUnits, if_neg hd, if_neg hm]
      push_cast
      linarith only [not_le.mp hm]

private theorem thirdRaw_neg_large (I : Instance) (i : Label I) (h : thirdRaw I i < 0) :
    1 / 2 < I.size i := by
  apply lt_of_not_ge
  intro hm
  by_cases hd : I.size i ≤ 1 / 3
  · rw [thirdRaw, price, priceUnits, if_pos hd] at h
    push_cast at h
    linarith only [h, I.size_pos i]
  · rw [thirdRaw, price, priceUnits, if_neg hd, if_pos hm] at h
    push_cast at h
    linarith only [h, not_le.mp hd]

private theorem count_large (I : Instance) : ∑ i, largeUnit (I.size i) ≤ opt I := by
  classical
  obtain ⟨pack, hp⟩ := (opt_spec I).2.1
  rw [← Finset.sum_fiberwise Finset.univ pack (fun i => largeUnit (I.size i))]
  exact (Finset.sum_le_sum (fun j _ => row_large_count_le_one _ I.size
    (fun i _ => I.size_pos i) (hp j))).trans (by simp)

/-- The debit is fixed before shuffling. It removes the total positive drift,
creates no negative entries, and satisfies the budget used in the top bill. -/
theorem third_reduction (I : Instance) :
    ∃ d : Label I → ℝ, (∀ i, 0 ≤ d i) ∧
      totalPrice I (1 / 3) + ∑ i, d i ≤ (3 / 2 : ℝ) * (opt I : ℝ) ∧
      (∑ i, (thirdRaw I i - d i)) ≤ 0 ∧
      (∀ i, -(1 / 4 : ℝ) < thirdRaw I i - d i) ∧
      (Finset.univ.filter fun i => thirdRaw I i - d i < 0).card ≤ opt I := by
  classical
  let t := ∑ i, thirdRaw I i
  let b := max t 0
  let M := ∑ i, pos (thirdRaw I i)
  have hb : 0 ≤ b := le_max_right _ _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  have htM : t ≤ M := Finset.sum_le_sum (fun i _ => le_max_left _ _)
  have hbM : b ≤ M := max_le htM hM
  let d := rowDebit (Finset.univ : Finset (Label I)) (thirdRaw I) b
  let θ := removalFraction M b
  have hθ : θ ≤ 1 := (removalFraction_bounds hM hb).2
  have hd : ∀ i, 0 ≤ d i := rowDebit_nonneg _ _ hb
  have hs : (∑ i, d i) = b := (rowDebit_sum _ _ hb).trans (min_eq_right hbM)
  have hdpos (i : Label I) (hi : 0 ≤ thirdRaw I i) : 0 ≤ thirdRaw I i - d i := by
    change 0 ≤ thirdRaw I i - θ * max (thirdRaw I i) 0
    rw [max_eq_left hi]
    have h := mul_le_mul_of_nonneg_right hθ hi
    linarith only [h]
  refine ⟨d, hd, ?_, ?_, ?_, ?_⟩
  · rw [hs, show b = max t 0 by rfl, add_max, add_zero]
    apply max_le _ (totalPrice_le I _ (by norm_num))
    change totalPrice I (1 / 3) + (∑ i, thirdRaw I i) ≤ _
    rw [thirdRaw_sum]
    have h := mul_le_mul_of_nonneg_left (volume_le_opt I) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith only [h]
  · rw [Finset.sum_sub_distrib, hs]
    exact sub_nonpos.mpr (le_max_left _ _)
  · intro i
    rcases le_total 0 (thirdRaw I i) with hi | hi
    · exact (by norm_num : -(1 / 4 : ℝ) < 0).trans_le (hdpos i hi)
    · change -(1 / 4 : ℝ) < thirdRaw I i - θ * max (thirdRaw I i) 0
      rw [max_eq_right hi, mul_zero, sub_zero]
      exact thirdRaw_floor I i
  · have hcmp (i : Label I) : (if thirdRaw I i - d i < 0 then 1 else 0) ≤ largeUnit (I.size i) := by
      split
      · rename_i hneg
        have hraw : thirdRaw I i < 0 := lt_of_not_ge (fun hi => not_lt_of_ge (hdpos i hi) hneg)
        rw [largeUnit, if_pos (thirdRaw_neg_large I i hraw)]
      · omega
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcmp i)
    rw [← Finset.sum_filter] at hc
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
    exact hc.trans (count_large I)

/-- A good reduced peak removes at least one integer bin from the top cap;
the averaging uses the original labelled shuffle throughout. -/
theorem third_nonfull_of_good_peak (I : Instance) (C : ℕ)
    (hC : (C : ℝ) = (3 / 2 : ℝ) * (opt I : ℝ) + 1) (hcap : ∀ π, bins I π ≤ C)
    (d : Label I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : totalPrice I (1 / 3) < (3 / 2 : ℝ) * (opt I : ℝ))
    (hdP : totalPrice I (1 / 3) + ∑ i, d i ≤ (3 / 2 : ℝ) * (opt I : ℝ)) :
    expectedBins I ≤ (C : ℝ) - permMean I (fun π =>
      if peak (wordStep (fun j => thirdRaw I (π j) - d (π j))) I.n ≤ 1 / 4 then 1 else 0) := by
  classical
  let G (π : Order I) : ℝ :=
    if peak (wordStep (fun j => thirdRaw I (π j) - d (π j))) I.n ≤ 1 / 4 then 1 else 0
  have hpoint (π : Order I) : (bins I π : ℝ) ≤ (C : ℝ) - G π := by
    by_cases hgood : peak (wordStep (fun j => thirdRaw I (π j) - d (π j))) I.n ≤ 1 / 4
    · have hnot : ¬ C ≤ bins I π := by
        intro hb
        have hb' : (C : ℝ) ≤ (bins I π : ℝ) := by exact_mod_cast hb
        rw [hC] at hb'
        exact not_lt_of_ge hgood (third_top_requires_peak I π d hd ht hdP hb')
      have hlt : bins I π + 1 ≤ C := by omega
      have hlt' : (bins I π : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast hlt
      dsimp only [G]
      rw [if_pos hgood]
      linarith only [hlt']
    · dsimp only [G]
      rw [if_neg hgood, sub_zero]
      exact_mod_cast hcap π
  change permMean I (fun π => (bins I π : ℝ)) ≤ (C : ℝ) - permMean I G
  rw [permMean_eq_expect, permMean_eq_expect]
  have h := Finset.expect_le_expect (s := (Finset.univ : Finset (Order I))) (fun π _ => hpoint π)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h
  exact h

end BFAbsolute.Head
