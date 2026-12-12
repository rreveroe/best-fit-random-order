import BFAbsolute.Prefix.RowFill

namespace BFAbsolute.Tail

open BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

/-- Number of high media in an offline row with no large items. -/
def highUnit (x : ℝ) : ℕ := if 1 / 3 ≤ x then 1 else 0

private theorem medium_negative_bounds (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1 / 2) :
    Prefix.negPart (quarterIncrement x) ≤ price (1 / 4) x / 3 - (highUnit x : ℝ) / 9 ∧
    Prefix.negPart (quarterIncrement x) ^ 2 ≤ price (1 / 4) x / 18 - (2 / 81 : ℝ) * highUnit x := by
  by_cases hd : x ≤ 1 / 4
  · have hh : ¬ (1 / 3 : ℝ) ≤ x := by linarith
    have hn : -(quarterIncrement x) ≤ 0 := by
      simp only [quarterIncrement, price, priceUnits, if_pos hd, Nat.cast_zero, zero_div]
      linarith
    simp only [Prefix.negPart, max_eq_right hn, price, priceUnits, highUnit, if_pos hd, if_neg hh, Nat.cast_zero]
    norm_num
  · by_cases hh : 1 / 3 ≤ x
    · have hn : Prefix.negPart (quarterIncrement x) ≤ 1 / 18 := by
        apply max_le _ (by norm_num)
        simp only [quarterIncrement, price, priceUnits, if_neg hd, if_pos hm, Nat.cast_one]
        linarith only [hh]
      have hs := pow_le_pow_left₀ (le_max_right _ _ : 0 ≤ Prefix.negPart (quarterIncrement x)) hn 2
      simp only [price, priceUnits, highUnit, if_neg hd, if_pos hm, if_pos hh, Nat.cast_one]
      constructor
      · exact hn.trans (by norm_num)
      · exact hs.trans (by norm_num)
    · have hn : Prefix.negPart (quarterIncrement x) ≤ 1 / 6 := by
        apply max_le _ (by norm_num)
        simp only [quarterIncrement, price, priceUnits, if_neg hd, if_pos hm, Nat.cast_one]
        linarith only [lt_of_not_ge hd]
      have hs := pow_le_pow_left₀ (le_max_right _ _ : 0 ≤ Prefix.negPart (quarterIncrement x)) hn 2
      simp only [price, priceUnits, highUnit, if_neg hd, if_pos hm, if_neg hh, Nat.cast_one, Nat.cast_zero]
      constructor
      · exact hn.trans (by norm_num)
      · exact hs.trans (by norm_num)

private theorem square_part_split (y : ℝ) : y ^ 2 = Prefix.posPart y ^ 2 + Prefix.negPart y ^ 2 := by
  rcases le_total 0 y with h | h
  · simp [Prefix.posPart, Prefix.negPart, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [Prefix.posPart, Prefix.negPart, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private theorem part_balance (y : ℝ) : Prefix.posPart y - Prefix.negPart y = y := by
  rcases le_total 0 y with h | h
  · simp [Prefix.posPart, Prefix.negPart, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [Prefix.posPart, Prefix.negPart, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Bounds `7/36` for a full triple row and `5/108` when it has at least two
media of size at least a third. These are full-price rows, so there is no
actual price removal to undo as the pay parameter increases. -/
theorem full_medium_row_squares {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hM : ∀ i ∈ S, x i ≤ 1 / 2) (hV : ∑ i ∈ S, x i ≤ 1)
    (hP : ∑ i ∈ S, price (1 / 4) (x i) = 3 / 2) :
    (∑ i ∈ S, quarterIncrement (x i) ^ 2) ≤ 7 / 36 ∧
    (2 ≤ ∑ i ∈ S, highUnit (x i) → (∑ i ∈ S, quarterIncrement (x i) ^ 2) ≤ 5 / 108) := by
  let a := fun i => quarterIncrement (x i)
  let N := ∑ i ∈ S, Prefix.negPart (a i)
  let P := ∑ i ∈ S, Prefix.posPart (a i)
  let M := ∑ i ∈ S, (highUnit (x i) : ℝ)
  have hraw : P - N ≤ -(1 / 6 : ℝ) := by
    have he : P - N = ∑ i ∈ S, a i := by
      dsimp only [P, N]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => part_balance (a i))
    rw [he]
    simp only [a, quarterIncrement, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hV, hP]
  have hneg := Finset.sum_le_sum (s := S) fun i hi => (medium_negative_bounds (x i) (hx i hi).le (hM i hi)).1
  have hsq := Finset.sum_le_sum (s := S) fun i hi => (medium_negative_bounds (x i) (hx i hi).le (hM i hi)).2
  have hDiv (f : α → ℝ) (d : ℝ) : (∑ i ∈ S, f i / d) = (∑ i ∈ S, f i) / d := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [Finset.sum_sub_distrib, hDiv, ← Finset.mul_sum, hP] at hneg hsq
  have hn : N ≤ 1 / 2 - M / 9 := by
    change N ≤ 3 / 2 / 3 - M / 9 at hneg
    linarith only [hneg]
  have hq : (∑ i ∈ S, Prefix.negPart (a i) ^ 2) ≤ 1 / 12 - (2 / 81 : ℝ) * M := by
    change (∑ i ∈ S, Prefix.negPart (a i) ^ 2) ≤ 3 / 2 / 18 - (2 / 81 : ℝ) * M at hsq
    linarith only [hsq]
  have hp0 : 0 ≤ P := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsum : (∑ i ∈ S, a i ^ 2) ≤ P ^ 2 + ∑ i ∈ S, Prefix.negPart (a i) ^ 2 := by
    have he : (∑ i ∈ S, a i ^ 2) = ∑ i ∈ S, (Prefix.posPart (a i) ^ 2 + Prefix.negPart (a i) ^ 2) :=
      Finset.sum_congr rfl (fun i _ => square_part_split (a i))
    rw [he, Finset.sum_add_distrib]
    exact add_le_add_right (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => le_max_right (a i) 0)) _
  constructor
  · have hP_le : P ≤ 1 / 3 := by linarith only [hn, hM0, hraw]
    have hP_sq := pow_le_pow_left₀ hp0 hP_le 2
    linarith only [hsum, hP_sq, hq, hM0]
  · intro h
    have hM2 : 2 ≤ M := by
      dsimp only [M]
      exact_mod_cast h
    have hP_le : P ≤ 1 / 9 := by linarith only [hn, hM2, hraw]
    have hP_sq := pow_le_pow_left₀ hp0 hP_le 2
    linarith only [hsum, hP_sq, hq, hM2]

end

end BFAbsolute.Tail
