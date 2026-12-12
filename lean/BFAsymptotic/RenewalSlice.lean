import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace BFAsymptotic

/-- L4-SLICE: exact centered decomposition at a possibly endogenous number
`k` of completed cycles. The remaining cost and length are path quantities. -/
theorem renewal_centered_decomposition (T G : ℕ → ℝ) (k : ℕ) (rate n B tailTime tailCost : ℝ)
    (ht : n = (∑ j ∈ Finset.range k, T j) + tailTime)
    (hg : B = (∑ j ∈ Finset.range k, G j) + tailCost) :
    B - rate*n = (∑ j ∈ Finset.range k, (G j - rate*T j)) + (tailCost-rate*tailTime) := by
  rw [ht, hg, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- L4-RESIDUAL: choosing the number of completed cycles from the sample
path costs at most one unfinished cycle in the deterministic bound.
This is why the probabilistic proof bounds a running maximum rather than
applying a fixed-length inequality at the endogenous index `k`. -/
theorem renewal_cut_deviation (T G : ℕ → ℝ) (k : ℕ) (rate n B tailTime tailCost L R : ℝ)
    (hr₀ : 0 ≤ rate) (hr₁ : rate ≤ 1)
    (ht : n = (∑ j ∈ Finset.range k, T j) + tailTime)
    (hg : B = (∑ j ∈ Finset.range k, G j) + tailCost)
    (hc₀ : 0 ≤ tailCost) (hc₁ : tailCost ≤ tailTime)
    (hleft : tailTime ≤ T k) (hmax : T k ≤ R)
    (hpre : |∑ j ∈ Finset.range k, (G j - rate*T j)| ≤ L) :
    |B - rate*n| ≤ L + R := by
  have htime : 0 ≤ tailTime := hc₀.trans hc₁
  have hlo := mul_nonneg hr₀ htime
  have hhi : rate*tailTime ≤ tailTime := by
    simpa using mul_le_mul_of_nonneg_right hr₁ htime
  have htail : |tailCost-rate*tailTime| ≤ tailTime := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [renewal_centered_decomposition T G k rate n B tailTime tailCost ht hg]
  refine (abs_add_le _ _).trans ?_
  exact add_le_add hpre (htail.trans (hleft.trans hmax))

end BFAsymptotic
