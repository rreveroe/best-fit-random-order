import BFAbsolute.Prefix.Clip

namespace BFAbsolute.Prefix

open BFAbsolute.Cut

noncomputable section

def quarterIncrement (x : ℝ) : ℝ := (4 / 3 : ℝ) * x - price (1 / 4) x

def largeUnit (x : ℝ) : ℕ := if 1 / 2 < x then 1 else 0

private theorem large_le_priceUnits (x : ℝ) : 2 * largeUnit x ≤ priceUnits (1 / 4) x := by
  by_cases h : 1 / 2 < x
  · have hd : ¬ x ≤ (1 / 4 : ℝ) := by linarith
    rw [largeUnit, priceUnits, if_pos h, if_neg hd, if_neg h.not_ge, mul_one]
  · rw [largeUnit, if_neg h, mul_zero]
    exact Nat.zero_le _

theorem row_large_count_le_one {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hV : ∑ i ∈ S, x i ≤ 1) : ∑ i ∈ S, largeUnit (x i) ≤ 1 := by
  have hsum : (∑ i ∈ S, 2 * largeUnit (x i)) ≤ ∑ i ∈ S, priceUnits (1 / 4) (x i) :=
    Finset.sum_le_sum fun i _ => large_le_priceUnits (x i)
  rw [← Finset.mul_sum] at hsum
  have h := row_units_le_three S x (1 / 4) le_rfl hx hV
  omega

private theorem piece_raw_sq_le (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    quarterIncrement x ^ 2 ≤ 4 / 9 * x - price (1 / 4) x / 6 + (largeUnit x : ℝ) / 18 := by
  by_cases hd : x ≤ 1 / 4
  · have hl : ¬ (1 / 2 : ℝ) < x := by linarith
    have hp := mul_nonneg hx (sub_nonneg.mpr hd)
    simp only [quarterIncrement, price, priceUnits, largeUnit, if_pos hd, if_neg hl, Nat.cast_zero, zero_div]
    nlinarith only [hp]
  · by_cases hm : x ≤ 1 / 2
    · have hpos : 0 ≤ (4 / 3 : ℝ) * x - 1 / 2 + 1 / 6 := by linarith only [lt_of_not_ge hd]
      have hneg : 0 ≤ (1 / 6 : ℝ) - ((4 / 3 : ℝ) * x - 1 / 2) := by linarith
      have h := mul_nonneg hpos hneg
      simp only [quarterIncrement, price, priceUnits, largeUnit, if_neg hd, if_pos hm,
        if_neg (not_lt_of_ge hm), Nat.cast_zero, Nat.cast_one, zero_div]
      nlinarith only [h, lt_of_not_ge hd]
    · have hL : (1 / 2 : ℝ) < x := lt_of_not_ge hm
      have hpos : 0 ≤ (4 / 3 : ℝ) * x - 1 + 1 / 3 := by linarith
      have hneg : 0 ≤ (1 / 3 : ℝ) - ((4 / 3 : ℝ) * x - 1) := by linarith
      have h := mul_nonneg hpos hneg
      simp only [quarterIncrement, price, priceUnits, largeUnit, if_neg hd, if_neg hm, if_pos hL,
        Nat.cast_one, Nat.cast_ofNat]
      nlinarith only [h, hL]

/-- The raw row envelope follows from piecewise one-item inequalities,
without enumerating vertices of a size polytope. -/
theorem quarter_raw_row_squares {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hx1 : ∀ i ∈ S, x i ≤ 1) (hV : ∑ i ∈ S, x i ≤ 1) :
    ∑ i ∈ S, quarterIncrement (x i) ^ 2 ≤
      1 / 4 + (3 / 2 - ∑ i ∈ S, price (1 / 4) (x i)) / 6 := by
  have h := Finset.sum_le_sum (s := S) fun i hi => piece_raw_sq_le (x i) (hx i hi).le (hx1 i hi)
  have hL : (∑ i ∈ S, (largeUnit (x i) : ℝ)) ≤ 1 := by
    exact_mod_cast row_large_count_le_one S x hx hV
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    div_eq_mul_inv, ← Finset.sum_mul] at h
  linarith only [h, hL, hV]

def negPart (y : ℝ) : ℝ := max (-y) 0

def posPart (y : ℝ) : ℝ := max y 0

private theorem negPart_le_price (x : ℝ) (hx : 0 ≤ x) :
    negPart (quarterIncrement x) ≤ price (1 / 4) x / 3 := by
  apply max_le _ (div_nonneg (price_nonneg _ _) (by norm_num))
  by_cases hd : x ≤ 1 / 4
  · simp only [quarterIncrement, price, priceUnits, if_pos hd, Nat.cast_zero, zero_div]
    linarith
  · by_cases hm : x ≤ 1 / 2
    · simp only [quarterIncrement, price, priceUnits, if_neg hd, if_pos hm, Nat.cast_one]
      linarith only [lt_of_not_ge hd]
    · simp only [quarterIncrement, price, priceUnits, if_neg hd, if_neg hm, Nat.cast_ofNat]
      linarith only [lt_of_not_ge hm]

private theorem negPart_sq_le_piece (x : ℝ) (hx : 0 ≤ x) :
    negPart (quarterIncrement x) ^ 2 ≤ price (1 / 4) x / 18 + (largeUnit x : ℝ) / 18 := by
  have h := negPart_le_price x hx
  have h0 : 0 ≤ negPart (quarterIncrement x) := le_max_right _ _
  have hsq := pow_le_pow_left₀ h0 h 2
  refine hsq.trans ?_
  by_cases hd : x ≤ 1 / 4
  · have hl : ¬ (1 / 2 : ℝ) < x := by linarith
    norm_num [price, priceUnits, largeUnit, hd, hl]
  · by_cases hm : x ≤ 1 / 2
    · have hl : ¬ (1 / 2 : ℝ) < x := not_lt_of_ge hm
      simp only [price, priceUnits, largeUnit, if_neg hd, if_pos hm, if_neg hl, Nat.cast_zero, Nat.cast_one]
      norm_num
    · have hl : (1 / 2 : ℝ) < x := lt_of_not_ge hm
      simp only [price, priceUnits, largeUnit, if_neg hd, if_neg hm, if_pos hl, Nat.cast_one, Nat.cast_ofNat]
      norm_num

/-- Negative mass and negative squares of a feasible row, separately bounded. -/
theorem quarter_neg_row {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hV : ∑ i ∈ S, x i ≤ 1) :
    (∑ i ∈ S, negPart (quarterIncrement (x i))) ≤ 1 / 2 ∧
    (∑ i ∈ S, negPart (quarterIncrement (x i)) ^ 2) ≤ 5 / 36 := by
  have hP := row_price_le_three_halves S x (1 / 4) le_rfl hx hV
  have hL : (∑ i ∈ S, (largeUnit (x i) : ℝ)) ≤ 1 := by
    exact_mod_cast row_large_count_le_one S x hx hV
  have hneg := Finset.sum_le_sum (s := S) fun i hi => negPart_le_price (x i) (hx i hi).le
  have hsq := Finset.sum_le_sum (s := S) fun i hi => negPart_sq_le_piece (x i) (hx i hi).le
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at hneg hsq
  exact ⟨by linarith only [hneg, hP], by linarith only [hsq, hP, hL]⟩

end

end BFAbsolute.Prefix
