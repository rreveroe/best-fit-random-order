import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace BFAsymptotic

/-- L4-AMP: finite conditioning pays at most bad mass divided by event
mass, times the maximum absolute deviation. No iid or BF property is used. -/
theorem conditioned_mean_deviation {X : Type*} (E : Finset X) (p f : X → ℝ)
    (center r M : ℝ) (hr : 0 ≤ r)
    (hp : ∀ x ∈ E, 0 ≤ p x) (hM : ∀ x ∈ E, |f x - center| ≤ M)
    (hE : 0 < ∑ x ∈ E, p x) :
    |(∑ x ∈ E, p x * f x) / (∑ x ∈ E, p x) - center| ≤
      r + M * ((∑ x ∈ E with r < |f x - center|, p x) / (∑ x ∈ E, p x)) := by
  classical
  let d := ∑ x ∈ E, p x
  let Bad := E.filter (fun x => r < |f x - center|)
  have hdiv : (∑ x ∈ E, p x * f x) / d - center = (∑ x ∈ E, p x * (f x - center)) / d := by
    rw [div_sub' hE.ne']
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hdiv, abs_div, abs_of_pos hE]
  apply (div_le_iff₀ hE).2
  have hsplit : (r + M * ((∑ x ∈ Bad, p x) / d)) * d = r*d + (∑ x ∈ Bad, p x)*M := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hE.ne', mul_comm M]
  rw [hsplit]
  have hs : (∑ x ∈ E, |p x * (f x - center)|) ≤ r*d + (∑ x ∈ Bad, p x)*M := by
    dsimp only [Bad, d]
    rw [mul_comm r, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rw [abs_mul, abs_of_nonneg (hp x hx)]
    by_cases hbad : r < |f x - center|
    · rw [if_pos hbad]
      exact (mul_le_mul_of_nonneg_left (hM x hx) (hp x hx)).trans
        (le_add_of_nonneg_left (mul_nonneg (hp x hx) hr))
    · rw [if_neg hbad, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hbad) (hp x hx)
  exact (Finset.abs_sum_le_sum_abs (fun x => p x * (f x - center)) E).trans hs

end BFAsymptotic
