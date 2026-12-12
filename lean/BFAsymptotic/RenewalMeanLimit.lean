import BFAsymptotic.FixedTransfer

namespace BFAsymptotic
open Filter CycleLaw BFShared

/-- The finite-horizon error in the transfer theorem is genuinely of
smaller order than the number of arrivals. -/
theorem transfer_scale_div_tendsto_zero :
    Tendsto (fun n : ℕ => transferScale n/(n:ℝ)) atTop (nhds 0) := by
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N,hN⟩ := exists_nat_gt ((max b 0)^2)
    refine ⟨N, fun n hn => (le_max_left b 0).trans ?_⟩
    apply (Real.le_sqrt (le_max_right b 0) (Nat.cast_nonneg _)).mpr
    exact hN.le.trans (by exact_mod_cast hn)
  have hzero : Tendsto (fun n : ℕ => Real.sqrt (4/Real.sqrt (n:ℝ))) atTop (nhds 0) := by
    have hv := tendsto_inv_atTop_zero.comp hroot
    have h4 := hv.const_mul (4:ℝ)
    have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp (by simpa only [mul_zero] using h4)
    simpa only [Function.comp_apply,div_eq_mul_inv, Real.sqrt_zero] using hs
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))) _ hzero
  apply eventually_atTop.mpr
  refine ⟨1,fun n hn => ?_⟩
  have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : (0:ℝ) < (n:ℝ) := zero_lt_one.trans_le h1
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hlog : Real.log ((n:ℝ)+1) ≤ 4*Real.sqrt (n:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN)
    rw [Real.log_sqrt hN.le] at h
    have hs : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt (n:ℝ) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt h0.le]
      nlinarith only [h1]
    linarith only [h,hs]
  have he : Real.sqrt ((n:ℝ)*Real.log ((n:ℝ)+1))/(n:ℝ) = Real.sqrt (Real.log ((n:ℝ)+1)/(n:ℝ)) := by
    rw [Real.sqrt_mul h0.le, Real.sqrt_div (Real.log_nonneg (by linarith only [h1]))]
    have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 h0
    field_simp
    rw [Real.sq_sqrt h0.le]
  rw [he]
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ h0 (Real.sqrt_pos.2 h0)).mpr
  have hh := mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg (n:ℝ))
  rw [mul_assoc, ← pow_two,Real.sq_sqrt h0.le] at hh
  exact hh

/-- A deterministic error bound of the already proved transfer scale
selects the same limiting coefficient for any unbounded observation clock. -/
theorem normalized_mean_tendsto {size : ℕ → ℕ} (hsize : Tendsto size atTop atTop)
    {f : ℕ → ℝ} {b C : ℝ}
    (h : ∀ᶠ n in atTop, |f n-b*(size n:ℝ)| ≤ C*transferScale (size n)) :
    Tendsto (fun n => f n/(size n:ℝ)) atTop (nhds b) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hC := (transfer_scale_div_tendsto_zero.comp hsize).const_mul C
  have hbound : ∀ᶠ n in atTop, ‖f n/(size n:ℝ)-b‖ ≤ C*(transferScale (size n)/(size n:ℝ)) := by
    have hpos := hsize.eventually (eventually_ge_atTop (1:ℕ))
    filter_upwards [h,hpos] with n hh hn
    have hn' : (0:ℝ) < (size n:ℝ) := by exact_mod_cast (show 0 < size n by omega)
    have he : f n/(size n:ℝ)-b = (f n-b*(size n:ℝ))/(size n:ℝ) := by
      rw [sub_div,mul_div_cancel_right₀ _ hn'.ne']
    rw [Real.norm_eq_abs,he,abs_div,abs_of_pos hn']
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hh hn'.le
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound (by simpa only [mul_zero, Function.comp_apply] using hC)

/-- Both finite estimates for the reference alphabet use the same
complete-word law. Its unconditioned per-arrival mean tends to the cycle
reward divided by the cycle length, without an extra renewal axiom. -/
theorem reference_mean_and_fixed_error {A : Type*} [Fintype A] [DecidableEq A]
    (p : CycleLaw A) (hp : ∀ v, 0 < p.weight v)
    (size : A → ℝ) (minimum : ℝ) (hm : ∀ v, minimum ≤ size v)
    (q : CycleLaw (ReturnWord size minimum)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a*returnTime u)))
    (hM : q.average (fun u => Real.exp (a*returnTime u)) ≤ M) :
    Tendsto (fun n : ℕ => (p.iid n).average (fun w => ((runFrom [] ((List.ofFn w).map size)).length : ℝ))/(n:ℝ))
      atTop (nhds (cycleRate q returnTime returnGain)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Instance) (s : Label I → A),
      (∀ i, I.size i = size (s i)) →
      (∀ v, p.weight v * (I.n : ℝ) = (Fintype.card {i // s i = v} : ℝ)) →
      |expectedBins I-cycleRate q returnTime returnGain*(I.n:ℝ)| ≤ C*transferScale I.n := by
  have hself (v : A) : p.weight v ≤ Real.exp (a/2)*p.weight v := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (p.nonneg v)
  obtain ⟨Ci,_,hi⟩ := iid_mean_transfer p size minimum hm q hw a M ha hs hM
  obtain ⟨qi,hqi,hei⟩ := hi p hself
  have hqie := complete_cycle_law_unique p size minimum qi q hqi hw
  rw [hqie] at hei
  obtain ⟨Cf,hCf,hf⟩ := fixed_composition_transfer p size minimum hm q hw a M ha hs hM
  obtain ⟨qf,hqf,hef⟩ := hf p hp hself
  have hqfe := complete_cycle_law_unique p size minimum qf q hqf hw
  rw [hqfe] at hef
  refine ⟨?_, Cf,hCf,hef⟩
  apply normalized_mean_tendsto (size := id) tendsto_id (C := Ci)
  exact (eventually_ge_atTop (1 : ℕ)).mono (fun n hn => hei n hn)

/-- Positive integrable excess implies a strictly greater cycle rate.
The time denominator is the shared complete cycle's positive mean. -/
theorem cycle_rate_gt_of_signed_mean {A : Type*} (q : CycleLaw A) (T G : A → ℝ) (c : ℝ)
    (hT : Summable (fun u => q.weight u*T u)) (hG : Summable (fun u => q.weight u*G u))
    (hpos : 0 < q.average T) (hgap : 0 < q.average (fun u => G u-c*T u)) :
    c < cycleRate q T G := by
  have he : q.average (fun u => G u-c*T u) = q.average G-c*q.average T := by
    unfold average
    simp_rw [mul_sub,mul_left_comm (q.weight _) c]
    rw [Summable.tsum_sub hG (hT.mul_left _),tsum_mul_left]
  rw [he] at hgap
  unfold cycleRate
  exact (lt_div_iff₀ hpos).mpr (sub_pos.mp hgap)

end BFAsymptotic
