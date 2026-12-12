import BFAsymptotic.WarmMaskLaw

namespace BFAsymptotic.WarmSampling

/-- Full deterministic blocks of width H can sum their collision cost
against the harmonic series in the number of blocks. The last partial
block is not included. There is no stopping rule in this estimate. -/
theorem calendar_collision_sum (m H k : ℕ) (hH : 0 < H) (hfull : H*k ≤ m) :
    (∑ j : Fin k, (H:ℝ)^3 / (m-j.val*H : ℝ)) ≤
      (H:ℝ)^2 * ∑ j : Fin k, 1 / ((j.val:ℝ)+1) := by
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
  rw [Finset.mul_sum,← Equiv.sum_comp e (fun j : Fin k => (H:ℝ)^2*(1/((j.val:ℝ)+1)))]
  apply Finset.sum_le_sum
  intro j _
  rw [← he j]
  have hkj : 0 < (k:ℝ)-j.val := sub_pos.mpr (by exact_mod_cast j.isLt)
  have hb : (H:ℝ)*((k:ℝ)-j.val) ≤ (m:ℝ)-j.val*H := by linarith only [hm]
  have hc := (mul_pos hp hkj).trans_le hb
  rw [show (H:ℝ)^2*(1/((k:ℝ)-j.val)) = (H:ℝ)^2/((k:ℝ)-j.val) by rw [mul_one_div]]
  apply (div_le_div_iff₀ hc hkj).2
  calc
    (H:ℝ)^3*((k:ℝ)-j.val) = (H:ℝ)^2*((H:ℝ)*((k:ℝ)-j.val)) := by ring
    _ ≤ (H:ℝ)^2*((m:ℝ)-j.val*H) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- For two sub-CDFs of the form `p F`, one can multiply the conditional
comparison by the remaining mass. No division by a rare small-item mass is
paid in the final cost. Works with the sub-CDF for the unreserved pool too. -/
theorem conditional_cdf_mass_error (p pr F Fr : ℝ) (hF : 0 ≤ F ∧ F ≤ 1) :
    |pr*(Fr-F)| ≤ |pr*Fr-p*F| + |pr-p| := by
  calc
    |pr*(Fr-F)| = |(pr*Fr-p*F)+(p-pr)*F| := by congr 1; ring
    _ ≤ |pr*Fr-p*F|+|(p-pr)*F| := abs_add_le ..
    _ ≤ |pr*Fr-p*F|+|pr-p| := by
      rw [abs_mul,abs_sub_comm p pr,abs_of_nonneg hF.1]
      exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) hF.2) _

end BFAsymptotic.WarmSampling
