import BFAsymptotic.ReturnNormalization

namespace BFAsymptotic
open CycleLaw Filter

/-- A linear upper allowance on unfinished paths can be removed in the
arrival-clock limit. For the completed paths we integrate the exact signed
score over disjoint prefix cylinders, not over a selected sample of cycles. -/
theorem lower_of_signed_arrival_bounds {A : Type*} [Fintype A] (p : CycleLaw A)
    (size : A → ℝ) (m : ℝ) (q : CycleLaw (ReturnWord size m)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M C y : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (hs : Summable (fun u => q.weight u * Real.exp (a * returnTime u)))
    (hM : q.average (fun u => Real.exp (a * returnTime u)) ≤ M)
    (f : ReturnWord size m → ℝ) (hf : Summable (fun u => q.weight u * f u))
    (F : (n : ℕ) → (Fin n → A) → ℝ)
    (hdone : ∀ n (w : Fin n → A) (u : ReturnWord size m), u.val <+: List.ofFn w → F n w = f u)
    (hwait : ∀ n (w : Fin n → A), NoObservedReturn size m w → F n w ≤ n+C)
    (hlower : ∀ᶠ n in atTop, y ≤ (p.iid n).average (F n)) : y ≤ q.average f := by
  classical
  let U := ReturnWord size m
  let S (n : ℕ) : Finset U :=
    letI : Finite (↑({u : U | u.val.length ≤ n} : Set U)) := bounded_return_finite size m n
    (Set.toFinite {u : U | u.val.length ≤ n}).toFinset
  have hS (n : ℕ) (u : U) : u ∈ S n ↔ u.val.length ≤ n := by simp [S]
  have hsums : Tendsto (fun n => ∑ u ∈ S n, q.weight u * f u) atTop (nhds (q.average f)) := by
    apply hf.hasSum.comp
    apply tendsto_atTop_atTop.mpr
    intro B
    refine ⟨∑ u ∈ B, u.val.length, ?_⟩
    intro n hn u hu
    exact (hS n u).mpr ((Finset.single_le_sum (fun v _ => Nat.zero_le v.val.length) hu).trans hn)
  have hscale : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hnc : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-a*n)) atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale).const_mul a⁻¹
    simp only [mul_zero] at h
    convert h using 1
    funext n
    simp only [Function.comp_apply, pow_one, neg_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hac : Tendsto (fun n : ℕ => Real.exp (-a*n)) atTop (nhds 0) := by
    simpa only [Function.comp_apply,pow_zero,one_mul,neg_mul] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hscale)
  have hlim : Tendsto (fun n : ℕ => (n+C)* (M * Real.exp (-a*n))) atTop (nhds 0) := by
    have h := (hnc.const_mul M).add (hac.const_mul (C*M))
    simp only [mul_zero,add_zero] at h
    convert h using 1
    funext n
    ring
  have hsplit (n : ℕ) : (p.iid n).average (F n) ≤
      (∑ u ∈ S n, q.weight u * f u) + (n+C)*(M*Real.exp (-a*n)) := by
    let E (u : U) (w : Fin n → A) := u.val <+: List.ofFn w
    let b (w : Fin n → A) := ∑ u ∈ S n, f u * indicator (E u) w
    have hb (w : Fin n → A) : F n w ≤ b w + (n+C)*indicator (NoObservedReturn size m) w := by
      by_cases hh : NoObservedReturn size m w
      · have hz : b w = 0 := Finset.sum_eq_zero (fun v _ => by rw [indicator_no (fun hv : E v w => hh ⟨v,hv⟩),mul_zero])
        rw [hz,zero_add,indicator_yes hh,mul_one]
        exact hwait n w hh
      · obtain ⟨u,hu⟩ := not_not.mp hh
        have hmem := (hS n u).mpr (by simpa using hu.length_le)
        have huniq (v : U) (hv : E v w) : v = u := by
          apply Subtype.ext
          rcases prefix_comparable hv hu with h | h
          · exact first_return_prefix_unique v.property u.property h
          · exact (first_return_prefix_unique u.property v.property h).symm
        rw [indicator_no hh, mul_zero,add_zero,hdone n w u hu]
        unfold b
        rw [Finset.sum_eq_single u, indicator_yes (show E u w from hu),mul_one]
        · intro v _ hv; rw [indicator_no (fun h : E v w => hv (huniq v h)),mul_zero]
        · exact fun h => False.elim (h hmem)
    have hc : (p.iid n).average b = ∑ u ∈ S n, q.weight u * f u := by
      have he (u : U) (hu : u ∈ S n) : q.weight u = (p.iid n).mass (E u) := by
        rw [hw, iid_prefix_cylinder_mass p _ n ((hS n u).mp hu)]
      rw [Finset.sum_congr rfl (fun u hu => congrArg (fun w => w*f u) (he u hu))]
      unfold mass average b
      simp_rw [tsum_fintype, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      funext u
      apply Finset.sum_congr rfl
      intro w _
      ring
    refine ((p.iid n).average_le hb Summable.of_finite Summable.of_finite).trans ?_
    have he : (p.iid n).average (fun w => b w+(n+C)*indicator (NoObservedReturn size m) w) =
        (p.iid n).average b + (n+C)*(p.iid n).mass (NoObservedReturn size m) := by
      unfold mass average
      simp_rw [mul_add, mul_left_comm ((p.iid n).weight _) (n+C)]
      rw [Summable.tsum_add Summable.of_finite Summable.of_finite,tsum_mul_left]
    rw [he,hc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (return_tail_bound p size m n q hw a M ha hs hM) (by positivity)) _
  have ht := hsums.add hlim
  rw [add_zero] at ht
  exact ge_of_tendsto ht (hlower.mono fun n hn => hn.trans (hsplit n))

end BFAsymptotic
