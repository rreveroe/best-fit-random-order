import BFAbsolute.Rank78.FixedBatchScale
import BFAbsolute.Rank78.Expectation
import Mathlib.Tactic.IntervalCases

namespace BFAbsolute.Rank78.FixedBatch
open BFShared

noncomputable section

/-- Any excess over the total of the small-mode comparator can be added
as a nonnegative bump to its first positive coordinate. -/
def smallBump (k d : ℕ) : ℝ := max 0 (52*((batchSize k-1 : ℕ) + d : ℕ)/(k:ℝ)-10)

private theorem batch_rank_le {k : ℕ} (hk : 78 ≤ k) : 6*(batchSize k-1) ≤ k-1 := by
  unfold batchSize
  omega

private theorem small_charge_integer {k d : ℕ} (hk : 78 ≤ k) (hd : 41*d < 2*k) :
    25*(494+52*(batchSize k-1+d)) ≤ 423*k := by
  have hj := batch_rank_le hk
  by_cases H : 85 ≤ k
  · omega
  · have hk' : k ≤ 84 := by omega
    interval_cases k <;> norm_num [batchSize] at * <;> omega

theorem small_charge_and_bump {k d : ℕ} (hk : 78 ≤ k) (hd : 41*d < 2*k) :
    (494:ℝ)/k+smallBump k d ≤ 173/25 := by
  have hk' : (78:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith only [hk']
  have h0 : (494:ℝ)/k ≤ 173/25 := by
    apply (div_le_iff₀ hk0).2
    linarith only [hk']
  have hb : (494+52*((batchSize k-1+d : ℕ):ℝ))/(k:ℝ) ≤ 423/25 := by
    apply (div_le_iff₀ hk0).2
    have hi : 25*(494+52*((batchSize k-1+d : ℕ):ℝ)) ≤ 423*(k:ℝ) := by
      exact_mod_cast small_charge_integer hk hd
    linarith only [hi]
  unfold smallBump
  rw [add_max,add_zero]
  apply max_le h0
  rw [← add_sub_assoc, ← add_div]
  linarith only [hb]

theorem small_scaled_total {k d : ℕ} (hk : 78 ≤ k) :
    -39+(78:ℝ)/k*feeAllowance .small k (batchSize k-1) d ≤ 23+smallBump k d := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : -39+(78:ℝ)/k*feeAllowance .small k (batchSize k-1) d =
      23+(52*((batchSize k-1+d : ℕ):ℝ)/k-10) := by
    simp only [feeAllowance,Nat.cast_add]
    field_simp [hk'.ne'] <;> ring
  rw [he]
  exact add_le_add_left (le_max_right _ _) _

theorem middle_scaled_total {k d : ℕ} (hk : 78 ≤ k) (hd : 41*d < 2*k) :
    -39+(78:ℝ)/k*feeAllowance .middle k (batchSize k-1) d ≤ 14 := by
  have hj := batch_rank_le hk
  have hi : 26*(k+5*(batchSize k-1)+3*d) ≤ 53*k := by omega
  have h : 26*((k:ℝ)+5*((batchSize k-1 : ℕ):ℝ)+3*d) ≤ 53*(k:ℝ) := by exact_mod_cast hi
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  suffices (78:ℝ)*feeAllowance .middle k (batchSize k-1) d / k ≤ 53 by
    rw [div_mul_eq_mul_div]
    linarith only [this]
  apply (div_le_iff₀ hk').2
  unfold feeAllowance
  linarith only [h]

theorem large_scaled_total {k d : ℕ} (hk : 78 ≤ k) (hd : 41*d < 2*k) :
    -39+(78:ℝ)/k*feeAllowance .large k (batchSize k-1) d ≤ 14 := by
  have hj := batch_rank_le hk
  have hi : 78*(3*(batchSize k-1)+2*d) ≤ 53*k := by omega
  have h : 78*(3*((batchSize k-1 : ℕ):ℝ)+2*d) ≤ 53*(k:ℝ) := by exact_mod_cast hi
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  suffices (78:ℝ)*feeAllowance .large k (batchSize k-1) d / k ≤ 53 by
    rw [div_mul_eq_mul_div]
    linarith only [this]
  apply (div_le_iff₀ hk').2
  exact h

/-- Eliminate the proof-only change of units on one actual instance. -/
theorem ratio_of_scaled_mean_Z (I : Instance) (hk : 78 ≤ opt I)
    (h : ((78:ℝ)/opt I)*permMean I (fun π => (Z I π : ℝ)) ≤ -117/5000) :
    ratio I ≤ (29999/20000 : ℝ) := by
  have hs : 0 < (78:ℝ)/opt I := (scale_coefficients hk).1
  apply ratio_le_of_mean_Z
  apply (mul_le_mul_left hs).1
  have hk0 : (0:ℝ) < opt I := by exact_mod_cast (show 0 < opt I by omega)
  have he : ((78:ℝ)/opt I)*(-6*(opt I:ℝ)/20000) = -117/5000 := by
    field_simp [hk0.ne'] <;> ring
  simpa only [he] using h

end
end BFAbsolute.Rank78.FixedBatch
