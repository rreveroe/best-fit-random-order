import BFAsymptotic.TemplateMoments
import BFAsymptotic.WarmFiniteMax

namespace BFAsymptotic
open WarmSampling

noncomputable section

private theorem expected_abs_le_sqrt_second {Ω : Type*} [Fintype Ω] (p : CycleLaw Ω) (f : Ω → ℝ) :
    p.average (fun x => |f x|) ≤ Real.sqrt (p.average (fun x => f x^2)) := by
  let u (x : Ω) := Real.sqrt (p.weight x)
  let v (x : Ω) := u x*|f x|
  have hu (x : Ω) : u x ^ 2 = p.weight x := Real.sq_sqrt (p.nonneg x)
  have hv (x : Ω) : v x ^ 2 = p.weight x*f x^2 := by
    dsimp only [v]
    rw [mul_pow,hu,sq_abs]
  have he (x : Ω) : u x*v x = p.weight x*|f x| := by
    dsimp only [v]
    rw [← mul_assoc,← pow_two,hu]
  have hp : (∑ x, p.weight x) = 1 := by simpa only [tsum_fintype] using p.total
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  simp only [hu,hv,he,hp,Real.sqrt_one,one_mul,CycleLaw.average,tsum_fintype] at h ⊢
  exact h

/-- U2-DEVIATION: if template slots have at least the mean demand in
each rounded class, the summed positive overload is controlled by the
two variance sums. The counts need not be independent of each other
for this step. No bound on the number of original sizes is used. -/
theorem template_expected_overload {Ω A : Type*} [Fintype Ω] [Fintype A]
    (p : CycleLaw Ω) (X Y : A → Ω → ℝ) (hmean : ∀ i, p.average (X i) ≤ p.average (Y i)) :
    let vx (i : A) := p.average (fun w => (X i w-p.average (X i))^2)
    let vy (i : A) := p.average (fun w => (Y i w-p.average (Y i))^2)
    p.average (fun w => ∑ i, max 0 (X i w-Y i w)) ≤
      Real.sqrt (Fintype.card A:ℝ) * (Real.sqrt (∑ i, vx i)+Real.sqrt (∑ i, vy i)) := by
  dsimp only
  let fx (i : A) (w : Ω) := X i w-p.average (X i)
  let fy (i : A) (w : Ω) := Y i w-p.average (Y i)
  let vx (i : A) := p.average (fun w => (fx i w)^2)
  let vy (i : A) := p.average (fun w => (fy i w)^2)
  have hbound (i : A) (w : Ω) : max 0 (X i w-Y i w) ≤ |fx i w|+|fy i w| := by
    apply max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have h₁ := le_abs_self (fx i w)
    have h₂ := neg_le_abs (fy i w)
    dsimp only [fx,fy] at h₁ h₂
    linarith only [h₁,h₂,hmean i]
  have hmean' (i : A) : p.average (fun w => max 0 (X i w-Y i w)) ≤ Real.sqrt (vx i)+Real.sqrt (vy i) := by
    have hm := finite_avg_mono p (hbound i)
    rw [finite_avg_add] at hm
    exact hm.trans (add_le_add (expected_abs_le_sqrt_second p (fx i)) (expected_abs_le_sqrt_second p (fy i)))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmean' i)
  have hs (v : A → ℝ) (hv : ∀ i, 0 ≤ v i) :
      (∑ i, Real.sqrt (v i)) ≤ Real.sqrt (Fintype.card A:ℝ)*Real.sqrt (∑ i, v i) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset A) (fun _ => 1) (fun i => Real.sqrt (v i))
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Real.sq_sqrt (hv _)] using h
  have hvx (i : A) : 0 ≤ vx i := by
    simpa only [CycleLaw.average_const] using finite_avg_mono p (f := fun _ => 0) (fun w => sq_nonneg (fx i w))
  have hvy (i : A) : 0 ≤ vy i := by
    simpa only [CycleLaw.average_const] using finite_avg_mono p (f := fun _ => 0) (fun w => sq_nonneg (fy i w))
  rw [finite_avg_sum]
  change (∑ i, p.average (fun w => max 0 (X i w-Y i w))) ≤
    Real.sqrt (Fintype.card A:ℝ)*(Real.sqrt (∑ i, vx i)+Real.sqrt (∑ i, vy i))
  exact hsum.trans (by rw [Finset.sum_add_distrib,mul_add]; exact add_le_add (hs vx hvx) (hs vy hvy))

end
end BFAsymptotic
