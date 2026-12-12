import BFAsymptotic.WarmUniformRemainder

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

/-- Normalize by the actual number of remaining labels, not by the
number of small labels. Both threshold families can use this bound;
for a sub-CDF use a sentinel above the upper threshold. -/
theorem residual_normalized_deviation_mean {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (R : Finset (Fin n)) (hR : R.card = r) (score : Fin n → ℝ)
    (cut : ℝ → ℝ → Prop) (hc : ∀ x y z, x ≤ y → cut y z → cut x z) :
    mean (fun π : Equiv.Perm (Fin n) => thresholdDeviation cut score r (permutedSet π R)/(r:ℝ)) ≤
      9/Real.sqrt (r:ℝ) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := zero_lt_one.trans_le hr'
  have hs : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos.2 hr₀
  have hp := threshold_deviation_mean hn R hR score cut hc
  have hh : Real.sqrt (1+(r:ℝ)) ≤ (3/2:ℝ)*Real.sqrt (r:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hr₀.le]
    nlinarith only [hr']
  have he : mean (fun π : Equiv.Perm (Fin n) => thresholdDeviation cut score r (permutedSet π R)/(r:ℝ)) =
      mean (fun π : Equiv.Perm (Fin n) => thresholdDeviation cut score r (permutedSet π R))/(r:ℝ) := by
    simp only [mean,div_eq_mul_inv,← Finset.sum_mul,mul_assoc]
    congr 1
    exact mul_comm _ _
  rw [he]
  apply (div_le_iff₀ hr₀).2
  have hz : 9/Real.sqrt (r:ℝ)*(r:ℝ) = 9*Real.sqrt (r:ℝ) := by
    calc
      _ = 9/Real.sqrt (r:ℝ)*(Real.sqrt (r:ℝ))^2 := by rw [Real.sq_sqrt hr₀.le]
      _ = _ := by field_simp [hs.ne']
  rw [hz]
  linarith only [hp,hh]

private theorem inv_sqrt_sum (k : ℕ) : (∑ j ∈ Finset.range k, 1/Real.sqrt ((j:ℝ)+1)) ≤ 2*Real.sqrt (k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    let x := Real.sqrt ((k:ℝ)+1)
    let y := Real.sqrt (k:ℝ)
    have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
    have hy : y ≤ x := Real.sqrt_le_sqrt (by linarith)
    have hx₂ : x^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hy₂ : y^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    have he : 1/x ≤ 2*(x-y) := by
      apply (div_le_iff₀ hx).2
      have hm := mul_le_mul_of_nonneg_left (show x+y ≤ 2*x from by linarith) (sub_nonneg.mpr hy)
      nlinarith only [hm,hx₂,hy₂]
    change (∑ j ∈ Finset.range k, 1/Real.sqrt ((j:ℝ)+1)) ≤ 2*y at ih
    change (∑ j ∈ Finset.range k, 1/Real.sqrt ((j:ℝ)+1))+1/x ≤ 2*x
    linarith only [he,ih]

/-- Total of the fixed-calendar remaining-population errors. Each term
uses its deterministic remaining label count r. No term is taken at an
after-the-fact cutting point. -/
theorem residual_sqrt_calendar (m H k : ℕ) (hH : 0 < H) (hfull : H*k ≤ m) :
    (∑ j : Fin k, (H:ℝ)/Real.sqrt (m-j.val*H : ℝ)) ≤ 2*Real.sqrt (m:ℝ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hm : (H:ℝ)*k ≤ m := by exact_mod_cast hfull
  let e : Equiv.Perm (Fin k) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have he (j : Fin k) : (k:ℝ)-j.val = (e j).val+1 := by
    have heq : k = j.val+(e j).val+1 := by
      change k = j.val+j.rev.val+1
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega
    exact (sub_eq_iff_eq_add).2 (by exact_mod_cast (show k = (e j).val+1+j.val from by omega))
  calc
    _ ≤ ∑ j : Fin k, Real.sqrt (H:ℝ) * (1/Real.sqrt ((e j).val+1)) := by
      apply Finset.sum_le_sum
      intro j _
      have hB : (H:ℝ)*((e j).val+1) ≤ (m:ℝ)-j.val*H := by rw [← he]; linarith only [hm]
      have hpos : 0 < (H:ℝ)*((e j).val+1) := mul_pos hp (by positivity)
      have hd : 0 < Real.sqrt ((H:ℝ)*((e j).val+1)) := Real.sqrt_pos.2 hpos
      calc
        _ ≤ (H:ℝ)/Real.sqrt ((H:ℝ)*((e j).val+1)) :=
          div_le_div_of_nonneg_left hp.le hd (Real.sqrt_le_sqrt hB)
        _ = _ := by
          rw [Real.sqrt_mul hp.le]
          have h₁ := Real.sqrt_pos.2 hp
          have h₂ : 0 < Real.sqrt ((e j).val+1:ℝ) := Real.sqrt_pos.2 (by positivity)
          field_simp [h₁.ne',h₂.ne']
          nlinarith only [Real.sq_sqrt hp.le]
    _ = Real.sqrt (H:ℝ)*(∑ j : Fin k, 1/Real.sqrt ((j.val:ℝ)+1)) := by
      rw [Equiv.sum_comp e (fun j : Fin k => Real.sqrt (H:ℝ)*(1/Real.sqrt ((j.val:ℝ)+1))),Finset.mul_sum]
    _ ≤ Real.sqrt (H:ℝ)*(2*Real.sqrt (k:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1/Real.sqrt ((j:ℝ)+1)) k]
      exact inv_sqrt_sum k
    _ ≤ _ := by
      rw [show Real.sqrt (H:ℝ)*(2*Real.sqrt (k:ℝ)) = 2*Real.sqrt ((H:ℝ)*k) by rw [Real.sqrt_mul hp.le]; ring]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num)

/-- Aggregate the three unconditional residual errors after the
mass-weighted convolution transfer: ordinary CDF, unreserved sub-CDF,
and small proportion. Two CDFs and the small proportion can be evaluated
on the same sample, with no independence assumption between them. -/
theorem residual_cdf_drift_budget (m H k : ℕ) (hH : 0 < H) (hfull : H*k ≤ m)
    (E E' Eprop : Fin k → ℝ)
    (hE : ∀ j, E j ≤ 9/Real.sqrt (m-j.val*H : ℝ))
    (hE' : ∀ j, E' j ≤ 9/Real.sqrt (m-j.val*H : ℝ))
    (hprop : ∀ j, Eprop j ≤ 9/Real.sqrt (m-j.val*H : ℝ)) :
    (H:ℝ)/2 * ∑ j, (2*E j+2*E' j+4*Eprop j) ≤ 72*Real.sqrt (m:ℝ) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin k) _ =>
    (show (H:ℝ)/2*(2*E j+2*E' j+4*Eprop j) ≤ 36*((H:ℝ)/Real.sqrt (m-j.val*H : ℝ)) from by
      have h := mul_le_mul_of_nonneg_left (show 2*E j+2*E' j+4*Eprop j ≤ 8*(9/Real.sqrt (m-j.val*H : ℝ)) from by
        linarith only [hE j,hE' j,hprop j]) (show 0 ≤ (H:ℝ)/2 from by positivity)
      convert h using 1
      ring))
  simp only [← Finset.mul_sum] at hsum
  have hs := mul_le_mul_of_nonneg_left (residual_sqrt_calendar m H k hH hfull) (show (0:ℝ) ≤ 36 by norm_num)
  linarith only [hsum,hs]

end
end BFAsymptotic.WarmSampling
