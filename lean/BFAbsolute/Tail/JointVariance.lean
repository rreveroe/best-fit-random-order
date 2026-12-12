import BFAbsolute.Tail.Bill
import BFAbsolute.Tail.SuffixVariance

namespace BFAbsolute.Tail

open BFShared

/-- Finite-shuffle Cauchy–Schwarz. The score and suffix weight need not be
independent, nor negatively correlated. -/
theorem permMean_mul_le_sqrt (I : Instance) (f g : Order I → ℝ) :
    permMean I (fun π => f π * g π) ≤
      Real.sqrt (permMean I (fun π => f π ^ 2)) * Real.sqrt (permMean I (fun π => g π ^ 2)) := by
  classical
  let N : ℝ := Fintype.card (Order I)
  let F := ∑ π : Order I, f π ^ 2
  let G := ∑ π : Order I, g π ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 < N := perm_card_pos I
  have hl := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Order I)) f g
  change (∑ π : Order I, f π * g π) / N ≤ Real.sqrt (F / N) * Real.sqrt (G / N)
  rw [Real.sqrt_div hF, Real.sqrt_div hG, div_mul_div_comm, Real.mul_self_sqrt hN.le]
  exact div_le_div_of_nonneg_right hl hN.le

theorem permMean_sq_add_le (I : Instance) (f g : Order I → ℝ) :
    (permMean I (fun π => (f π + g π) ^ 2)) ≤
      (Real.sqrt (permMean I (fun π => f π ^ 2)) + Real.sqrt (permMean I (fun π => g π ^ 2))) ^ 2 := by
  have hf := le_permMean I (fun π => f π ^ 2) 0 (fun _ => sq_nonneg _)
  have hg := le_permMean I (fun π => g π ^ 2) 0 (fun _ => sq_nonneg _)
  have h := permMean_mul_le_sqrt I f g
  have he : (fun π => (f π + g π) ^ 2) = fun π => f π ^ 2 + 2 * (f π * g π) + g π ^ 2 := by funext a; ring
  rw [he]
  simp only [permMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc] at *
  nlinarith only [h, Real.sq_sqrt hf, Real.sq_sqrt hg]

/-- Joint correction in the units of `cell_saving`. It uses the actual `H`
coming from the fixed-slot signed population, and accepts any separately
proved variance bound `V` for the scaled waiting score. -/
theorem NearCell.jointVariance {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I)
    (Z : Order I → ℝ) (a V v : ℝ)
    (hV : (permMean I (fun π => (Z π - a * (opt I : ℝ)) ^ 2)) ≤ V * (opt I : ℝ))
    (hv : (Real.sqrt V + Real.sqrt (suffixVarianceUpper e.band e.index e.regime)) ^ 2 ≤ v) :
    (permMean I (fun π =>
      ((Z π + e.suffixWeight π / 3 - (a * (opt I : ℝ) + permMean I e.suffixWeight / 3)) / (opt I : ℝ)) ^ 2)) ≤
        v / (opt I : ℝ) := by
  let k : ℝ := opt I
  let f := fun π => Z π - a * k
  let g := fun π => (e.suffixWeight π - permMean I e.suffixWeight) / 3
  let H := suffixVarianceUpper e.band e.index e.regime
  have hk' : 0 < k := by change (0 : ℝ) < (opt I : ℝ); exact_mod_cast (opt_spec I).1
  have hH := e.suffixWeight_variance hk
  have hf : 0 ≤ permMean I (fun π => f π ^ 2) := le_permMean I _ 0 (fun _ => sq_nonneg _)
  have hg : 0 ≤ permMean I (fun π => g π ^ 2) := le_permMean I _ 0 (fun _ => sq_nonneg _)
  have hV0 : 0 ≤ V := nonneg_of_mul_nonneg_left (hf.trans hV) hk'
  have hH0 : 0 ≤ H := nonneg_of_mul_nonneg_left (hg.trans hH) hk'
  have h := permMean_sq_add_le I f g
  have hl := add_le_add (Real.sqrt_le_sqrt hV) (Real.sqrt_le_sqrt hH)
  have hsq := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hl 2
  have hu : (Real.sqrt (V * k) + Real.sqrt (H * k)) ^ 2 = (Real.sqrt V + Real.sqrt H) ^ 2 * k := by
    rw [Real.sqrt_mul hV0, Real.sqrt_mul hH0, ← add_mul, mul_pow, Real.sq_sqrt hk'.le]
  rw [hu] at hsq
  have hsum := h.trans (hsq.trans (mul_le_mul_of_nonneg_right hv hk'.le))
  have he : (fun π => ((Z π + e.suffixWeight π / 3 - (a * k + permMean I e.suffixWeight / 3)) / k) ^ 2) =
      fun π => (f π + g π) ^ 2 / k ^ 2 := by
    funext π
    rw [div_pow]
    congr 1
    dsimp only [f, g]
    ring
  change permMean I _ ≤ v / k
  rw [he]
  have hd : permMean I (fun π => (f π + g π) ^ 2 / k ^ 2) = permMean I (fun π => (f π + g π) ^ 2) / k ^ 2 := by
    simp only [permMean, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [hd]
  have hdiv := div_le_div_of_nonneg_right hsum (sq_nonneg k)
  exact hdiv.trans_eq (by field_simp [hk'.ne'])

/-- The remaining probabilistic inputs for the bill are the scaled score's
mean and variance. The actual prefix and suffix-weight parts are discharged. -/
theorem NearCell.saving_from_score_moments {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I)
    (Z : Order I → ℝ) (a V v : ℝ)
    (hjoin : ∀ π : Order I,
      let G := guardedCost (opt I : ℝ) e.band.pay (BFAbsolute.Prefix.clipped I e.band.pay π) (Z π)
      let U := volumeCost (opt I : ℝ) (e.suffixWeight π)
      (bins I π : ℝ) ≤ G + max (U - G) 0)
    (hZ : permMean I Z = a * (opt I : ℝ))
    (hV : (permMean I (fun π => (Z π - a * (opt I : ℝ)) ^ 2)) ≤ V * (opt I : ℝ))
    (hv : (Real.sqrt V + Real.sqrt (suffixVarianceUpper e.band e.index e.regime)) ^ 2 ≤ v) :
    (3 / 2 : ℝ) - ratio I ≥ e.band.pay + a / 2 -
      endpointCost (bandPrefixCost e.band e.index e.regime)
        ((1 - 79 / 100) / 3 - a - 2 * e.band.pay) v (1 / (opt I : ℝ)) :=
  cell_saving I (BFAbsolute.Prefix.clipped I e.band.pay) Z e.suffixWeight e.band.pay a
    (bandPrefixCost e.band e.index e.regime) v hjoin (BFAbsolute.Prefix.clipped_nonneg I e.band.pay)
    e.prefix_le hZ e.suffixWeight_mean_le (e.jointVariance hk Z a V v hV hv)

end BFAbsolute.Tail
