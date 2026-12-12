import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BFAsymptotic
open Polynomial

/-- The `i = 0` factor is one. Omitting it is what saves one in the degree. -/
noncomputable def normalizedFalling : ℕ → ℚ[X]
  | 0 => 1
  | 1 => 1
  | j+2 => normalizedFalling (j+1) * (1-C ((j+1 : ℕ) : ℚ)*X)

private theorem normalizedFalling_eval (j k : ℕ) (hk : 0 < k) :
    (normalizedFalling j).eval (1/(k:ℚ)) = (descPochhammer ℚ j).eval (k:ℚ) / (k:ℚ)^j := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  induction j with
  | zero => simp [normalizedFalling]
  | succ j ih =>
    cases j with
    | zero =>
      simp only [normalizedFalling, eval_one, descPochhammer_succ_eval, descPochhammer_zero, eval_one,
        Nat.cast_zero, sub_zero, one_mul, zero_add, pow_one]
      rw [div_self hk']
    | succ j =>
      rw [normalizedFalling, eval_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X,
        ih, descPochhammer_succ_eval, pow_succ]
      field_simp [hk']
      repeat' rw [descPochhammer_succ_eval]
      push_cast
      rw [pow_succ, pow_succ]
      ring

private theorem normalizedFalling_degree (j : ℕ) : (normalizedFalling j).natDegree ≤ j-1 := by
  induction j with
  | zero => simp [normalizedFalling]
  | succ j ih =>
    cases j with
    | zero => simp [normalizedFalling]
    | succ j =>
      rw [normalizedFalling]
      have hlin : (1-C ((j+1 : ℕ) : ℚ)*X : ℚ[X]).natDegree ≤ 1 := by
        have hm := natDegree_mul_le (p := C ((j+1 : ℕ) : ℚ)) (q := (X : ℚ[X]))
        have hm' : (C ((j+1 : ℕ) : ℚ)*X : ℚ[X]).natDegree ≤ 1 := by simpa only [natDegree_C, natDegree_X, zero_add] using hm
        exact (natDegree_sub_le _ _).trans (max_le (by simp) hm')
      exact natDegree_mul_le.trans (by omega)

/-- L3-G-DEGREE-CORE: the weak-order contribution with j distinct tiers
among m outer draws has degree at most m-1 in the inverse tier count.
This is the algebraic step; invariance of actual censored rewards under
changing concrete tiers is intentionally not assumed here. -/
theorem weak_order_weight_polynomial (m j : ℕ) (hj₀ : 0 < j) (hj : j ≤ m) :
    ∃ P : ℚ[X], P.natDegree ≤ m-1 ∧ ∀ k : ℕ, 0 < k →
      P.eval (1/(k:ℚ)) = (k.choose j : ℚ) / (k:ℚ)^m := by
  let P : ℚ[X] := C ((j.factorial : ℚ)⁻¹) * X^(m-j) * normalizedFalling j
  have hDegree := normalizedFalling_degree j
  refine ⟨P, ?_, fun k hk => ?_⟩
  · dsimp [P]
    have hp := natDegree_mul_le (p := C ((j.factorial : ℚ)⁻¹)) (q := ((X : ℚ[X])^(m-j)))
    have hp' : (C ((j.factorial : ℚ)⁻¹) * X^(m-j)).natDegree ≤ m-j := by simpa using hp
    have h := natDegree_mul_le (p := C ((j.factorial : ℚ)⁻¹) * X^(m-j)) (q := normalizedFalling j)
    omega
  · have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hmk : (k : ℚ)^m = (k:ℚ)^(m-j)*(k:ℚ)^j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    dsimp only [P]
    rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, normalizedFalling_eval j k hk,
      Nat.cast_choose_eq_descPochhammer_div, hmk, div_pow, one_pow]
    field_simp [hk',hf]

end BFAsymptotic
