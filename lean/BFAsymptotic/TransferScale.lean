import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp

namespace BFAsymptotic

noncomputable def transferScale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ)+1))

/-- L4-RATE: polynomial conditioning loss is absorbed by the Gaussian and
length tails. This is a uniform constant, not a pointwise big-O assertion. -/
theorem transfer_scale_bound (s : ℕ) (c d M : ℝ) (hc : 0 < c) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (err : ℝ), err ≤ n →
      (∀ x : ℝ, 0 ≤ x → x ≤ n → err ≤ x + (n : ℝ)*(((n+s-1).choose (s-1) : ℕ) : ℝ) *
        (2*Real.exp (-c*x^2/n) + ((n : ℝ)+1)*M*Real.exp (-d*x))) →
      err ≤ C*transferScale n := by
  let J : ℝ := (s+3 : ℕ)
  let K := 1 + J/c + J/d
  let F : ℝ := ((s : ℝ)+1)^s
  let S := Real.sqrt (Real.log 2)
  let C := K + F*(2+M)/S
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  have hk1 : 1 ≤ K := by
    dsimp [K]; linarith only [div_nonneg hJ hc.le, div_nonneg hJ hd.le]
  have hk0 : 0 ≤ K := zero_le_one.trans hk1
  have hcK : J ≤ c*K^2 := by
    have h₁ : J/c ≤ K := by dsimp [K]; linarith only [div_nonneg hJ hd.le]
    have h₂ := (div_le_iff₀ hc).mp h₁
    have h₃ : K ≤ K^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) hk0]
    exact h₂.trans (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left h₃ hc.le)
  have hdK : J ≤ d*K := by
    have h₁ : J/d ≤ K := by dsimp [K]; linarith only [div_nonneg hJ hc.le]
    simpa only [mul_comm] using (div_le_iff₀ hd).mp h₁
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hS : 0 < S := Real.sqrt_pos_of_pos (Real.log_pos (by norm_num))
  have hbonus : 0 ≤ F*(2+M)/S := div_nonneg (mul_nonneg hF (by linarith)) hS.le
  have hKC : K ≤ C := le_add_of_nonneg_right hbonus
  refine ⟨C,(zero_lt_one.trans_le hk1).trans_le hKC,fun n hn e he ht => ?_⟩
  let N : ℝ := (n : ℝ)+1
  let L := Real.log N
  let Q := transferScale n
  let r := K*Q
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hN : 2 ≤ N := by dsimp [N]; linarith only [hn1]
  have hN0 : 0 < N := (by norm_num : (0 : ℝ) < 2).trans_le hN
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith only [hN])
  have hLle : L ≤ (n : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos hN0
    dsimp [N] at hh
    linarith only [hh]
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hQsq : Q^2 = (n : ℝ)*L := Real.sq_sqrt (mul_nonneg hn0.le hL0)
  have hSQ : S ≤ Q := by
    apply Real.sqrt_le_sqrt
    exact (Real.log_le_log (by norm_num) hN).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hL0)
  have hLQ : L ≤ Q := by
    have hh := mul_le_mul_of_nonneg_right hLle hL0
    nlinarith only [hh,hQsq,hL0,hQ0]
  by_cases hbig : (n : ℝ) < r
  · exact he.trans (hbig.le.trans (mul_le_mul_of_nonneg_right hKC hQ0))
  have hrt : 0 ≤ r := mul_nonneg hk0 hQ0
  have hG : Real.exp (-c*r^2/n) ≤ (N^(s+3))⁻¹ := by
    have hpow : Real.exp (-J*L) = (N^(s+3))⁻¹ := by
      dsimp only [J,L]
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN0]
    rw [← hpow]
    apply Real.exp_le_exp.mpr
    have hh : r^2/(n : ℝ) = K^2*L := by
      dsimp only [r]
      rw [mul_pow,hQsq]
      field_simp [hn0.ne']
    rw [neg_mul, neg_div, mul_div_assoc, hh]
    have hh := mul_le_mul_of_nonneg_right hcK hL0
    linarith only [hh]
  have hT : Real.exp (-d*r) ≤ (N^(s+3))⁻¹ := by
    have hpow : Real.exp (-J*L) = (N^(s+3))⁻¹ := by
      dsimp only [J,L]
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN0]
    rw [← hpow]
    apply Real.exp_le_exp.mpr
    have hu := (mul_le_mul_of_nonneg_right hdK hL0).trans
      (mul_le_mul_of_nonneg_left hLQ (mul_nonneg hd.le hk0))
    dsimp only [r]
    linarith only [hu]
  have hchoose : (((n+s-1).choose (s-1) : ℕ) : ℝ) ≤ F*N^s := by
    have h₁ := Nat.choose_le_pow (n+s-1) (s-1)
    have h₂ : n+s-1 ≤ (s+1)*(n+1) := by nlinarith only [Nat.sub_le (n+s) 1, Nat.zero_le (s*n)]
    have hb : 1 ≤ ((s:ℝ)+1)*N := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (s:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg s)) hN0.le
      rw [one_mul] at h
      exact (by linarith only [hN] : 1 ≤ N).trans h
    have hT₁ : (((n+s-1).choose (s-1) : ℕ) : ℝ) ≤ ((n+s-1 : ℕ) : ℝ)^(s-1) := by exact_mod_cast h₁
    have hT₂ : ((n+s-1 : ℕ) : ℝ) ≤ ((s:ℝ)+1)*N := by
      dsimp only [N]
      exact_mod_cast h₂
    refine hT₁.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hT₂ _).trans ((pow_le_pow_right₀ hb (Nat.sub_le s 1)).trans_eq ?_))
    rw [mul_pow]
  have hnp : (n : ℝ) ≤ N := by dsimp [N]; linarith
  have hrbound : (n : ℝ)*(((n+s-1).choose (s-1) : ℕ) : ℝ)*
        (2*Real.exp (-c*r^2/n) + N*M*Real.exp (-d*r)) ≤ F*(2+M) := by
    have hA : 0 ≤ (2:ℝ)*Real.exp (-c*r^2/n) + N*M*Real.exp (-d*r) := by positivity
    have hB := add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hN0.le hM))
    have hC : 2*(N^(s+3))⁻¹ + N*M*(N^(s+3))⁻¹ ≤ N*(2+M)*(N^(s+3))⁻¹ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hN]) (inv_nonneg.mpr (pow_nonneg hN0.le _))
    have hD := mul_le_mul_of_nonneg_left hchoose hn0.le
    have hE : (n : ℝ)*(F*N^s) ≤ N*(F*N^s) := mul_le_mul_of_nonneg_right hnp (mul_nonneg hF (pow_nonneg hN0.le _))
    refine (mul_le_mul (hD.trans hE) (hB.trans hC) hA (mul_nonneg hN0.le (mul_nonneg hF (pow_nonneg hN0.le _)))).trans ?_
    have hcanc : N*(F*N^s)*(N*(2+M)*(N^(s+3))⁻¹) = F*(2+M)/N := by
      rw [pow_add]
      field_simp [hN0.ne']
    rw [hcanc, div_le_iff₀ hN0]
    have hh : 0 ≤ F*(2+M) := mul_nonneg hF (by linarith)
    nlinarith only [hN,hh]
  have hconst : F*(2+M) ≤ (F*(2+M)/S)*Q := by
    have hh := mul_le_mul_of_nonneg_left hSQ hbonus
    rwa [div_mul_cancel₀ _ hS.ne'] at hh
  exact (ht r hrt (le_of_not_gt hbig)).trans ((add_le_add_left hrbound _).trans
    (by
      have hfinal := add_le_add_left hconst (K*Q)
      have hEq : C*Q = K*Q + (F*(2+M)/S)*Q := add_mul _ _ _
      rw [← hEq] at hfinal
      exact hfinal))

end BFAsymptotic
