import BFAbsolute.Tail.SuffixMean

namespace BFAbsolute.Tail

open BFShared

noncomputable section

namespace NearCell

variable {I : Instance} (e : NearCell I)

def meanScore : ℝ := permMean I (fun π => (e.suffixScore π : ℝ))

def scaleCredit (a : ℝ) : ℝ := a * (opt I : ℝ) / e.meanScore

def scaledScore (a : ℝ) (π : Order I) : ℝ := e.scaleCredit a * (e.suffixScore π : ℝ)

/-- Deterministic scaling, using the original unconditional mean. No thinning
or guard conditioning is used in the scaled score. -/
theorem scaleCredit_bounds {a : ℝ} (ha : 0 ≤ a) (h : a * (opt I : ℝ) ≤ e.meanScore) :
    0 ≤ e.scaleCredit a ∧ e.scaleCredit a ≤ 1 := by
  have hp := mul_nonneg ha (Nat.cast_nonneg (opt I) : (0 : ℝ) ≤ (opt I : ℝ))
  have hmean : 0 ≤ e.meanScore := hp.trans h
  by_cases h₀ : e.meanScore = 0
  · simp [scaleCredit, h₀]
  · exact ⟨div_nonneg hp hmean, (div_le_one (lt_of_le_of_ne hmean (Ne.symm h₀))).mpr h⟩

theorem scaledScore_bounds {a : ℝ} (ha : 0 ≤ a) (h : a * (opt I : ℝ) ≤ e.meanScore) (π : Order I) :
    0 ≤ e.scaledScore a π ∧ e.scaledScore a π ≤ (e.suffixScore π : ℝ) := by
  have hh := e.scaleCredit_bounds ha h
  unfold scaledScore
  refine ⟨mul_nonneg hh.1 (Nat.cast_nonneg _), ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg (e.suffixScore π) : (0 : ℝ) ≤ _)

theorem scaledScore_mean {a : ℝ} (ha : 0 ≤ a) (h : a * (opt I : ℝ) ≤ e.meanScore) :
    permMean I (e.scaledScore a) = a * (opt I : ℝ) := by
  have hscale : permMean I (e.scaledScore a) = e.scaleCredit a * e.meanScore := by
    unfold scaledScore meanScore
    simp only [permMean, ← Finset.mul_sum, mul_div_assoc]
  rw [hscale, scaleCredit]
  by_cases h₀ : e.meanScore = 0
  · have he : a * (opt I : ℝ) = 0 := le_antisymm (h.trans_eq h₀) (mul_nonneg ha (Nat.cast_nonneg _))
    simp [h₀, he]
  · exact div_mul_cancel₀ _ h₀

end NearCell

end

end BFAbsolute.Tail
