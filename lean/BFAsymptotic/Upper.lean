import BFAsymptotic.ThresholdFinalScale

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

private theorem core_le_four_opt (I : Instance) : (coreMass I:ℝ) ≤ 4*opt I := by
  have H : (1/4:ℝ)*(coreMass I:ℝ) ≤ volume I := by
    rw [← quarterMark_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold quarterMark markScore
    split
    · linarith
    · simp only [mul_zero]
      exact (I.size_pos i).le
  linarith only [H,volume_le_opt I]

/-- U5 and U5-QUARTER: the bound is uniform within each OPT layer.
The absolute constant does not depend on the count of fillers or
on the number of distinct item sizes. -/
theorem expected_bins_uniform_upper (I : Instance) :
    expectedBins I ≤ (4/3:ℝ)*opt I+8000*(opt I:ℝ)^(9/10:ℝ) := by
  have hk : (1:ℝ) ≤ opt I := by exact_mod_cast (opt_spec I).1
  by_cases hs : (coreMass I:ℝ) ≤ (4/3:ℝ)*volume I
  · have h := few_core_mean I hs
    have hM : 1 ≤ (opt I:ℝ)^(9/10:ℝ) := Real.one_le_rpow hk (by norm_num)
    have hr : Real.sqrt (volume I) ≤ (opt I:ℝ)^(9/10:ℝ) := by
      apply (Real.sqrt_le_sqrt (volume_le_opt I)).trans
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    linarith only [h,hM,hr,volume_le_opt I]
  · have hl := lt_of_not_ge hs
    have hv : 0 ≤ volume I := Finset.sum_nonneg (fun i _ => (I.size_pos i).le)
    have hn : 0 < coreMass I := by exact_mod_cast (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) hv).trans_lt hl
    have hw : 0 < finalWidth (coreMass I) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    have hd : 0 < finalMesh (coreMass I) := Real.rpow_pos_of_pos (by exact_mod_cast hw) _
    have h := large_core_mean_unscaled I _ hw _ hd hl
    have he := final_scale (coreMass I) hn
    have hs' : (coreMass I:ℝ)^(9/10:ℝ) ≤ 4*(opt I:ℝ)^(9/10:ℝ) := by
      calc
        _ ≤ (4*(opt I:ℝ))^(9/10:ℝ) := Real.rpow_le_rpow (by positivity) (core_le_four_opt I) (by norm_num)
        _ = (4:ℝ)^(9/10:ℝ)*(opt I:ℝ)^(9/10:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by
          have h₄ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) (show (9/10:ℝ) ≤ 1 by norm_num)
          rw [Real.rpow_one] at h₄
          exact mul_le_mul_of_nonneg_right h₄ (by positivity)
    linarith only [h,he,hs']

/-- ASY-U, exactly the original shared ratio and shared asymptotic
limsup of worst fixed-OPT layers. No absolute ratio claim. -/
theorem upper : BFShared.rhoInf ≤ (4:ℝ)/3 := by
  apply rho_le_of_uniform_tail
  intro ε hε
  let q := (8000:ℝ)/ε
  let K := ⌈q^10⌉₊+1
  refine ⟨K,fun I hI => ?_⟩
  let k := (opt I:ℝ)
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast (opt_spec I).1
  have hq : 0 < q := div_pos (by norm_num) hε
  have hK : q^10 ≤ k := (Nat.le_ceil _).trans (by dsimp only [k]; exact_mod_cast (Nat.le_add_right (⌈q^10⌉₊ : ℕ) 1).trans hI)
  have hp : q ≤ k^(1/10:ℝ) := by
    have he := Real.rpow_le_rpow (show 0 ≤ q^10 by positivity) hK (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.rpow_natCast,← Real.rpow_mul hq.le] at he
    norm_num at he
    exact he
  have he : 8000*k^(9/10:ℝ) ≤ ε*k := by
    have h₁ := mul_le_mul_of_nonneg_left hp hε.le
    have h₂ : ε*q = 8000 := by dsimp [q]; field_simp [hε.ne']
    rw [h₂] at h₁
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hk.le (9/10:ℝ))
    have h₄ : k^(1/10:ℝ)*k^(9/10:ℝ) = k := by rw [← Real.rpow_add hk]; norm_num
    rw [mul_assoc,h₄] at h₃
    exact h₃
  unfold ratio
  apply (div_le_iff₀ hk).mpr
  have h := expected_bins_uniform_upper I
  change expectedBins I ≤ (4/3:ℝ)*k+8000*k^(9/10:ℝ) at h
  linarith only [h,he]

end
end BFAsymptotic
