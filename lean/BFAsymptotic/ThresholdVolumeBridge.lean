import BFAsymptotic.PermutationPrefixMaximum

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section

def totalVolume {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

def coreCount {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter (fun i => t < x i)).card

def volumeBridgeScore {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  x i-(totalVolume x/coreCount x t)*markScore (fun i => t < x i) i

/-- U4-P specialized to the physical-volume clock. The norm budget
contains no term proportional to the number of filler labels. -/
theorem volume_core_prefix_mean {n : ℕ} (x : Fin n → ℝ) (t : ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hc : 0 < coreCount x t) :
    (permLaw n).average (permPrefixPeak (volumeBridgeScore x t)) ≤
      6*Real.sqrt (1+2*(totalVolume x+(totalVolume x)^2/coreCount x t)) := by
  let p := totalVolume x
  let N := coreCount x t
  let f := markScore (fun i => t < x i)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hc
  have hp : 0 ≤ p := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hcount : (∑ i, f i) = (N:ℝ) := by simp only [f,markScore,Finset.sum_boole]; rfl
  have hz : ∑ i, volumeBridgeScore x t i = 0 := by
    change (∑ i, (x i-(p/N)*f i)) = 0
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hcount]
    change p-p/N*(N:ℝ)=0
    rw [div_mul_cancel₀ _ hN.ne',sub_self]
  have hn (i : Fin n) : 0 ≤ f i := by unfold f markScore; split <;> norm_num
  have hsq (i : Fin n) : ((f i)^2) = f i := by unfold f markScore; split <;> norm_num
  have hS : (∑ i, (volumeBridgeScore x t i)^2) ≤ p+p^2/N := by
    calc
      _ ≤ ∑ i, (x i+(p/N)^2*f i) := by
        apply Finset.sum_le_sum
        intro i _
        change (x i-(p/N)*f i)^2 ≤ _
        have he := mul_nonneg (hx i).1 (mul_nonneg (div_nonneg hp hN.le) (hn i))
        have he' := mul_le_mul_of_nonneg_left (hx i).2 (hx i).1
        have hf : ((p/N)*f i)^2 = (p/N)^2*f i := by rw [mul_pow,hsq]
        nlinarith only [he,he',hf]
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hcount]
        change p+(p/N)^2*(N:ℝ) = _
        field_simp [hN.ne']
  have h := permutation_centered_prefix_max (volumeBridgeScore x t) hz
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hS])) (by norm_num))

end
end BFAsymptotic
