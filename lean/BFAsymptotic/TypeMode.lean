import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BFAsymptotic

/-- The factorial kernel; on a fixed-total count vector at an integer mean
only a common factor is missing from its product to obtain multinomial mass. -/
noncomputable def countKernel (mean k : ℕ) : ℝ := (mean : ℝ)^k / (k.factorial : ℝ)

private theorem kernel_nonneg (m k : ℕ) : 0 ≤ countKernel m k := by
  exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

private theorem kernel_succ_mul (m k : ℕ) :
    (k + 1 : ℝ) * countKernel m (k + 1) = (m : ℝ) * countKernel m k := by
  unfold countKernel
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : (k + 1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [← mul_div_assoc, mul_div_mul_left _ _ hk]
  rw [← mul_div_assoc, mul_comm ((m : ℝ)^k) (m : ℝ)]

/-- L4-MODE-K: the scalar factor is maximized at its integer mean. This
includes the mean zero convention `0^0 = 1`. -/
theorem count_kernel_mode (m k : ℕ) : countKernel m k ≤ countKernel m m := by
  have rise (i : ℕ) (hi : i < m) : countKernel m i ≤ countKernel m (i+1) := by
    have ha : (0 : ℝ) < (i : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
    apply le_of_mul_le_mul_left _ ha
    rw [kernel_succ_mul]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg m i)
    exact_mod_cast hi
  have fall (i : ℕ) (hi : m ≤ i) : countKernel m (i+1) ≤ countKernel m i := by
    have ha : (0 : ℝ) < (i : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
    apply le_of_mul_le_mul_left _ ha
    rw [kernel_succ_mul]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg m i)
    exact_mod_cast (show m ≤ i+1 by omega)
  rcases le_or_gt m k with hk | hk
  · exact (antitoneOn_nat_Ici_of_succ_le fall) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk
  · have step (z : ℕ) (hz : k+z ≤ m) : countKernel m k ≤ countKernel m (k+z) := by
      induction z with
      | zero => simp
      | succ z ih => exact (ih (by omega)).trans (rise (k+z) (by omega))
    have he : k+(m-k)=m := by omega
    simpa only [he] using step (m-k) he.le

/-- L4-MODE-PROD: on the count-vector formula, the product is bounded by
its value at the mean vector. Identification with labelled type mass is
kept separate from this analytic comparison. -/
theorem count_kernel_product_mode {A : Type*} (S : Finset A) (mean k : A → ℕ) :
    ∏ a ∈ S, countKernel (mean a) (k a) ≤ ∏ a ∈ S, countKernel (mean a) (mean a) := by
  exact Finset.prod_le_prod (fun i _ => kernel_nonneg (mean i) (k i)) (fun i _ => count_kernel_mode (mean i) (k i))

/-- The common normalization factor cancels on a single total-count layer. -/
theorem fixed_total_factorial_mode {A : Type*} (S : Finset A) (mu k : A → ℕ)
    (n : ℕ) (hk : ∑ a ∈ S, k a = n) (hmu : ∑ a ∈ S, mu a = n) :
    (∏ a ∈ S, (((mu a : ℝ)/(n : ℝ)) ^ k a) / ((k a).factorial : ℝ)) ≤
      ∏ a ∈ S, (((mu a : ℝ)/(n : ℝ)) ^ mu a) / ((mu a).factorial : ℝ) := by
  have hfactor (b c : ℕ) : (((b : ℝ)/(n : ℝ)) ^ c) / (c.factorial : ℝ) =
      ((n : ℝ)⁻¹)^c * countKernel b c := by
    simp only [countKernel, div_eq_mul_inv, mul_pow]
    ac_rfl
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk, hmu]
  exact mul_le_mul_of_nonneg_left (count_kernel_product_mode S mu k)
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) n)

/-- A mode of a finite unit-mass law has probability at least reciprocal
cardinality. The type-count cardinal bound is not assumed in the proof. -/
theorem mode_mass_ge_inv_card {A : Type*} (S : Finset A) (weight : A → ℝ) (star : A)
    (hS : 0 < S.card) (hn : ∑ a ∈ S, weight a = 1)
    (hm : ∀ a ∈ S, weight a ≤ weight star) : 1 / (S.card : ℝ) ≤ weight star := by
  have h := Finset.sum_le_sum (s := S) hm
  rw [hn, Finset.sum_const, nsmul_eq_mul] at h
  have hp : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  exact (div_le_iff₀ hp).2 (by simpa only [mul_comm (weight star)] using h)

end BFAsymptotic
