import BFAsymptotic.ReturnNormalization

namespace BFAsymptotic
open CycleLaw

/-- A finite-horizon moment estimate certifies the complete first-return law.
The completed prefixes account for all the mass in the limit, not just for
the mass of the paths that returned within a selected horizon. -/
theorem complete_return_of_truncated_moment {A : Type*} [Fintype A] (p : CycleLaw A)
    (size : A → ℝ) (m : ℝ) (r M : ℝ) (hr : 1 < r)
    (cut : (n : ℕ) → (Fin n → A) → ℕ)
    (hcut : ∀ (n : ℕ) (w : Fin n → A) (u : ReturnWord size m), u.val <+: List.ofFn w → cut n w = u.val.length)
    (hno : ∀ (n : ℕ) (w : Fin n → A), NoObservedReturn size m w → cut n w = n)
    (hm : ∀ n, (p.iid n).average (fun w => r^(cut n w)) ≤ M) :
    ∃ q : CycleLaw (ReturnWord size m), (∀ u, q.weight u = prefixWeight p u.val) ∧
      Summable (fun u => q.weight u * r^u.val.length) ∧
      q.average (fun u => r^u.val.length) ≤ M := by
  classical
  let f (u : ReturnWord size m) := prefixWeight p u.val * r^u.val.length
  have lpos : 0 < r := zero_lt_one.trans hr
  have hnon (u : ReturnWord size m) : 0 ≤ f u :=
    mul_nonneg (return_weight_nonneg p size m u) (pow_nonneg lpos.le _)
  have hpart (S : Finset (ReturnWord size m)) : ∑ u ∈ S, f u ≤ M := by
    let n := ∑ u ∈ S, u.val.length
    let C (u : ReturnWord size m) (w : Fin n → A) := u.val <+: List.ofFn w
    let b (u : ReturnWord size m) := r^u.val.length
    let F (w : Fin n → A) := ∑ u ∈ S, b u * indicator (C u) w
    have he (u : ReturnWord size m) (hu : u ∈ S) : f u = b u * (p.iid n).mass (C u) := by
      rw [iid_prefix_cylinder_mass p _ n (Finset.single_le_sum (fun v _ => Nat.zero_le v.val.length) hu)]
      exact mul_comm _ _
    have hF (w : Fin n → A) : F w ≤ r^(cut n w) := by
      by_cases hh : ∃ u ∈ S, C u w
      · obtain ⟨u,hu,hc⟩ := hh
        have huniq (v : ReturnWord size m) (hv : C v w) : v = u := by
          apply Subtype.ext
          rcases prefix_comparable hv hc with h | h
          · exact first_return_prefix_unique v.property u.property h
          · exact (first_return_prefix_unique u.property v.property h).symm
        unfold F
        rw [Finset.sum_eq_single u, indicator_yes hc, mul_one, hcut n w u hc]
        · intro v _ hv
          rw [indicator_no (fun h : C v w => hv (huniq v h)), mul_zero]
        · exact fun h => False.elim (h hu)
      · have hz : F w = 0 := Finset.sum_eq_zero (fun v hv => by rw [indicator_no (fun hc => hh ⟨v,hv,hc⟩),mul_zero])
        rw [hz]; positivity
    refine le_trans ?_ ((p.iid n).average_le hF Summable.of_finite Summable.of_finite |>.trans (hm n))
    apply le_of_eq
    rw [Finset.sum_congr rfl he]
    unfold mass average F
    simp_rw [tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    funext w
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hsum := summable_of_sum_le hnon hpart
  let g (u : ReturnWord size m) := prefixWeight p u.val
  have hgs : Summable g := Summable.of_nonneg_of_le (return_weight_nonneg p size m)
    (fun u => (mul_one (g u)).symm.le.trans (mul_le_mul_of_nonneg_left (one_le_pow₀ hr.le) (return_weight_nonneg p size m u))) hsum
  have hup : (∑' u, g u) ≤ 1 := by
    apply hgs.tsum_le_of_sum_le
    intro S
    let n := ∑ u ∈ S, u.val.length
    let C (u : ReturnWord size m) (w : Fin n → A) := u.val <+: List.ofFn w
    have he (u : ReturnWord size m) (hu : u ∈ S) : g u = (p.iid n).mass (C u) :=
      (iid_prefix_cylinder_mass p _ n (Finset.single_le_sum (fun v _ => Nat.zero_le v.val.length) hu)).symm
    rw [Finset.sum_congr rfl he]
    apply (mass_disjoint_sum_le (p.iid n) S C (fun _ => True) ?_ (fun _ _ _ _ => trivial)).trans
      ((p.iid _).mass_le_one _)
    intro u _ v _ w hu hv
    apply Subtype.ext
    rcases prefix_comparable hu hv with h | h
    · exact first_return_prefix_unique u.property v.property h
    · exact (first_return_prefix_unique v.property u.property h).symm
  have hlow : 1 ≤ ∑' u, g u := by
    by_contra! hcontra
    let δ : ℝ := 1 - ∑' u, g u
    have hδ : 0 < δ := sub_pos.mpr hcontra
    have survive (n : ℕ) : δ ≤ (p.iid n).mass (NoObservedReturn size m) := by
      unfold NoObservedReturn
      rw [mass_complement, ← finite_return_mass]
      dsimp [δ]
      apply sub_le_sub_left
      exact Summable.tsum_le_tsum_of_inj (fun u : {u : ReturnWord size m // u.val.length ≤ n} => u.val)
        Subtype.val_injective (fun u _ => return_weight_nonneg p size m u) (fun _ => le_rfl) (hgs.subtype _) hgs
    have bound (n : ℕ) : r^n * (p.iid n).mass (NoObservedReturn size m) ≤ M := by
      unfold mass
      have he : (p.iid n).average (fun w => r^n*indicator (NoObservedReturn size m) w) =
          r^n*(p.iid n).average (indicator (NoObservedReturn size m)) := by
        unfold average; simp_rw [mul_left_comm ((p.iid n).weight _),tsum_mul_left]
      rw [← he]
      refine ((p.iid n).average_le ?_ Summable.of_finite Summable.of_finite).trans (hm n)
      intro w
      by_cases hw : NoObservedReturn size m w
      · rw [indicator_yes hw,mul_one,hno n w hw]
      · rw [indicator_no hw,mul_zero]; positivity
    obtain ⟨n,hn⟩ := exists_nat_gt (M/(δ*(r-1)))
    have h1 := (div_lt_iff₀ (mul_pos hδ (sub_pos.mpr hr))).mp hn
    have h2 : 1+(n:ℝ)*(r-1) ≤ r^n := by
      exact one_add_mul_sub_le_pow (by linarith only [hr]) n
    have h3 := (mul_le_mul_of_nonneg_left (survive n) (pow_nonneg lpos.le n)).trans (bound n)
    nlinarith only [h1,h3,hδ,mul_le_mul_of_nonneg_right h2 hδ.le]
  refine ⟨completeCycleLaw p size m hgs (le_antisymm hup hlow), fun _ => rfl, hsum, ?_⟩
  exact hsum.tsum_le_of_sum_le hpart

end BFAsymptotic
