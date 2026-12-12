import BFAsymptotic.PermutationFrontBridge

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section

def permPrefixPeak {N : ℕ} (a : Fin N → ℝ) (π : Equiv.Perm (Fin N)) : ℝ :=
  (Finset.univ : Finset (Fin (N+1))).sup' Finset.univ_nonempty (fun j => |permPrefix a j.val π|)

private def revOrder (N : ℕ) : Equiv.Perm (Fin N) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

private theorem reverse_prefix {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) (k : ℕ) (hk : k ≤ N) (π : Equiv.Perm (Fin N)) :
    permPrefix a (N-k) ((revOrder N).trans π) = -permPrefix a k π := by
  let e := revOrder N
  have hf (i : Fin N) : (e i).val < N-k ↔ k ≤ i.val := by
    change i.rev.val < N-k ↔ k ≤ i.val
    simp only [Fin.val_rev]
    have hi := i.isLt
    omega
  have he : permPrefix a (N-k) (e.trans π) = ∑ i : Fin N, if k ≤ i.val then a (π i) else 0 := by
    unfold permPrefix
    rw [← Equiv.sum_comp e (fun i => if i.val < N-k then a ((e.trans π) i) else 0)]
    simp only [Equiv.trans_apply,hf]
    have hee (i : Fin N) : e (e i) = i := Fin.rev_rev _
    simp only [hee]
  rw [he]
  have hsum : permPrefix a k π + (∑ i : Fin N, if k ≤ i.val then a (π i) else 0) = 0 := by
    unfold permPrefix
    rw [← Finset.sum_add_distrib]
    have h (i : Fin N) : (if i.val < k then a (π i) else 0)+(if k ≤ i.val then a (π i) else 0) = a (π i) := by
      by_cases hk : i.val < k
      · simp only [if_pos hk,if_neg (not_le_of_gt hk),add_zero]
      · simp only [if_neg hk,if_pos (Nat.le_of_not_gt hk),zero_add]
    simp only [h,Equiv.sum_comp,ha]
  linarith only [hsum]

private theorem first_half_dominates {N : ℕ} (a : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (j : ℕ) (hj : j ≤ N/2) :
    |permPrefix a j π| ≤ martMax (bridgeIncrement a) (N/2) π := by
  have h := martPartial_le_max (bridgeIncrement a) (N/2) π j hj
  rw [partial_is_bridge] at h
  by_cases H : N = 0
  · have h₀ : j=0 := by omega
    subst j
    simpa only [scaledBridge,permPrefix,Nat.not_lt_zero,if_false,Finset.sum_const_zero,mul_zero,zero_div,abs_zero] using h
  · have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H
    have hj' : (j:ℝ) < N := by exact_mod_cast (show j < N by omega)
    have hd : 0 < (N:ℝ)-j := sub_pos.mpr hj'
    have hle : 1 ≤ (N:ℝ)/((N:ℝ)-j) := (le_div_iff₀ hd).2 (by linarith only [Nat.cast_nonneg (α:=ℝ) j])
    have he : |scaledBridge a j π| = ((N:ℝ)/((N:ℝ)-j))*|permPrefix a j π| := by
      unfold scaledBridge
      rw [abs_div,abs_mul,abs_of_pos hN,abs_of_pos hd]
      ring
    rw [he] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hle).trans h

/-- U4-P: maximal centered prefix bound on a uniform full label order.
It depends on the sum of squared item scores, not the number of sizes.
The back half is treated by reversing the same order. -/
theorem permutation_centered_prefix_max {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) :
    (permLaw N).average (permPrefixPeak a) ≤ 6*Real.sqrt (1+2*∑ i, (a i)^2) := by
  let e := revOrder N
  let M := martMax (bridgeIncrement a) (N/2)
  have hM (π : Equiv.Perm (Fin N)) : 0 ≤ M π := by
    have h := martPartial_le_max (bridgeIncrement a) (N/2) π 0 (Nat.zero_le _)
    exact (abs_nonneg _).trans h
  have hpath (π : Equiv.Perm (Fin N)) : permPrefixPeak a π ≤ M π+M (e.trans π) := by
    unfold permPrefixPeak
    apply Finset.sup'_le
    intro j _
    by_cases h : j.val ≤ N/2
    · exact (first_half_dominates a π j.val h).trans (le_add_of_nonneg_right (hM _))
    · have hj : N-j.val ≤ N/2 := by have := j.isLt; omega
      have hr := first_half_dominates a (e.trans π) (N-j.val) hj
      rw [reverse_prefix a ha j.val (Nat.le_of_lt_succ j.isLt),abs_neg] at hr
      exact hr.trans (le_add_of_nonneg_left (hM _))
  have he : (permLaw N).average (fun π => M (e.trans π)) = (permLaw N).average M := by
    simp only [permLaw,uniform_average_mean]
    exact mean_comp ⟨fun π => e.trans π,fun π => e.symm.trans π,
      fun π => Equiv.ext (fun i => by simp),fun π => Equiv.ext (fun i => by simp)⟩ M
  have hp := finite_avg_mono (permLaw N) hpath
  rw [finite_avg_add,he] at hp
  have H := perm_front_bridge_max a ha
  change (permLaw N).average M ≤ _ at H
  linarith only [hp,H]

private theorem permPrefixPeak_scale {N : ℕ} (c : ℝ) (hc : 0 ≤ c) (a : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) : permPrefixPeak (fun i => c*a i) π = c*permPrefixPeak a π := by
  have he (j : Fin (N+1)) : |permPrefix (fun i => c*a i) j.val π| = c*|permPrefix a j.val π| := by
    have hh (i : Fin N) : (if i.val < j.val then c*a (π i) else 0) = c*(if i.val < j.val then a (π i) else 0) := by
      split <;> simp_all
    unfold permPrefix
    simp only [hh,← Finset.mul_sum,abs_mul,abs_of_nonneg hc]
  unfold permPrefixPeak
  simp only [he]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin (N+1) => |permPrefix a j.val π|) hj) hc
  · obtain ⟨j,hj,hM⟩ := Finset.exists_mem_eq_sup' (f := fun j : Fin (N+1) => |permPrefix a j.val π|) Finset.univ_nonempty
    rw [hM]
    exact Finset.le_sup' (fun j : Fin (N+1) => c*|permPrefix a j.val π|) hj

/-- Homogeneous U4-P. The zero-energy case is deterministic. For
positive energy apply the front/back bridge to normalized scores. -/
theorem perm_bridge_max {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) :
    (permLaw N).average (permPrefixPeak a) ≤ 6*Real.sqrt 3*Real.sqrt (∑ i,(a i)^2) := by
  let S := ∑ i, (a i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  by_cases h0 : S=0
  · have hz (i : Fin N) : a i = 0 := by
      have hf : (a i)^2 ≤ S := Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      rw [h0] at hf
      nlinarith only [hf]
    have hpeak : permPrefixPeak a = fun _ => 0 := by
      funext π
      simp only [permPrefixPeak,permPrefix,hz,ite_self,Finset.sum_const_zero,abs_zero,Finset.sup'_const]
    rw [hpeak,CycleLaw.average_const]
    positivity
  · let c := Real.sqrt S
    have hc : 0 < c := Real.sqrt_pos.2 (lt_of_le_of_ne hS (Ne.symm h0))
    have hc2 : c^2 = S := Real.sq_sqrt hS
    let z (i : Fin N) := c⁻¹*a i
    have hz : ∑ i, z i = 0 := by simp only [z,← Finset.mul_sum,ha,mul_zero]
    have hsum : ∑ i, (z i)^2 = 1 := by
      simp only [z,mul_pow,← Finset.mul_sum,inv_pow]
      change (c^2)⁻¹*S = 1
      rw [hc2,inv_mul_cancel₀ h0]
    have he : (fun i => c*z i) = a := by
      funext i
      dsimp only [z]
      rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
    have h := permutation_centered_prefix_max z hz
    rw [hsum,show (1:ℝ)+2*1 = 3 by norm_num] at h
    have eh : (permLaw N).average (permPrefixPeak a) = c*(permLaw N).average (permPrefixPeak z) := by
      rw [← he]
      have hscale : (fun π : Equiv.Perm (Fin N) => permPrefixPeak (fun i => c*z i) π) =
          fun π => c*permPrefixPeak z π := funext (permPrefixPeak_scale c hc.le z)
      change (permLaw N).average (fun π => permPrefixPeak (fun i => c*z i) π) = _
      rw [hscale,finite_avg_scale]
    rw [eh]
    exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq (mul_comm _ _)

end
end BFAsymptotic
