import BFAbsolute.Head.FullCutEvent
import BFAbsolute.Head.NumericsFullRate
import Mathlib.Data.Rat.BigOperators

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section

/-- The scored event is measured on the same original shuffle as the actual
cut. Its fixed projection is not conditioned on any cut outcome. -/
def fullThirdE2Score {I : Instance} (A : FullThirdMatching I) (π : Order I) : ℝ :=
  (NumericsFull.e2Indicator 6 ((project I (thirdStock I) π).map A.code) : ℝ)

/-- The complete projected E2 event on any matching at six optimal bins has
the historical, kernel-checked exact acceptance mean. -/
theorem full_third_E2_score_mean_six {I : Instance} (A : FullThirdMatching I) (hopt : opt I = 6) :
    permMean I (fullThirdE2Score A) = (8491 / 59400 : ℝ) := by
  unfold fullThirdE2Score
  rw [A.coded_expect (fun w => (NumericsFull.e2Indicator 6 w : ℝ))]
  change (𝔼 τ : Equiv.Perm (Fin (2 * opt I)), (NumericsFull.e2Indicator 6 (NumericsFull.labelledWord τ) : ℝ)) = _
  rw [show 2 * opt I = 12 by omega]
  have h := NumericsFull.e2Event_six
  simp only [Fintype.expect_eq_sum_div_card] at h ⊢
  simpa [Rat.cast_div, Rat.cast_sum] using congrArg (fun q : ℚ => (q : ℝ)) h

/-- The actual exceptional six-bin long-cut event is bounded by the exact
acceptance rate of the complete projected condition. -/
theorem full_third_six_low_peak_E2_mean_le (I : Instance) (hfull : totalPrice I (1 / 3) = 9)
    (hopt : opt I = 6) :
    permMean I (fun π => if bins I π = 10 ∧ 2 ≤ oldCount I π (1 / 3) ∧
      maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3 then (1 : ℝ) else 0) ≤ 8491 / 59400 := by
  classical
  have hf : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ) := by rw [hfull, hopt]; norm_num
  obtain ⟨A⟩ := exists_full_third_matching I hf
  rw [← full_third_E2_score_mean_six A hopt]
  apply permMean_mono I
  intro π
  by_cases h : bins I π = 10 ∧ 2 ≤ oldCount I π (1 / 3) ∧ maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3
  · have he := full_third_six_low_peak_E2_event A hfull hopt h.1 h.2.1 h.2.2
    rw [if_pos h]
    unfold fullThirdE2Score NumericsFull.e2Indicator
    rw [if_pos he]
    norm_num
  · rw [if_neg h]
    unfold fullThirdE2Score NumericsFull.e2Indicator
    split <;> norm_num

end

end BFAbsolute.Head
