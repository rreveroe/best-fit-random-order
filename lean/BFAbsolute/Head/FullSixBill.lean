import BFAbsolute.Head.FullEight
import BFAbsolute.Head.FullCutEventRate
import BFAbsolute.Head.E1CountRate
import Mathlib.Data.Rat.BigOperators

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- Uniform probability of the fixed-stock E1 projection on a six-bin input.
The proof does not condition on any event of the actual run. -/
theorem full_third_E1_score_mean_six {I : Instance} (A : FullThirdMatching I) (hk : opt I = 6) :
    permMean I (eventScore fun π => E1Count.E1 ((project I (thirdStock I) π).map A.code)) =
      (11923 / 380160 : ℝ) := by
  classical
  have hscore (π : Order I) : eventScore (fun τ => E1Count.E1 ((project I (thirdStock I) τ).map A.code)) π =
      (E1Count.e1Indicator ((project I (thirdStock I) π).map A.code) : ℝ) := by
    unfold eventScore E1Count.e1Indicator
    split <;> simp_all
  rw [show eventScore (fun π => E1Count.E1 ((project I (thirdStock I) π).map A.code)) =
      (fun π => (E1Count.e1Indicator ((project I (thirdStock I) π).map A.code) : ℝ)) from funext hscore]
  rw [A.coded_expect (fun w => (E1Count.e1Indicator w : ℝ))]
  change (𝔼 τ : Equiv.Perm (Fin (2 * opt I)), (E1Count.e1Indicator (NumericsFull.labelledWord τ) : ℝ)) = _
  rw [show 2 * opt I = 12 by omega]
  have h := E1Count.e1Event_twelve
  simp only [Fintype.expect_eq_sum_div_card] at h ⊢
  simpa [Rat.cast_div, Rat.cast_sum] using congrArg (fun q : ℚ => (q : ℝ)) h

/-- The only remaining event premise in the full-six proof: a low-peak,
short-cut ten-bin run has a complete ranked core word accepted by E1. -/
def SixShortE1 : Prop := ∀ (I : Instance) (A : FullThirdMatching I) (π : Order I),
  opt I = 6 → totalPrice I (1 / 3) = 9 → bins I π = 10 → oldCount I π (1 / 3) = 1 →
  maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3 → E1Count.E1 ((project I (thirdStock I) π).map A.code)

/-- Assemble the full-six branch from actual cut geometry, the exact E2
actual-event bound, and the exact uniform E1 count. `hshort` is not a
numerical assumption; it is the displayed physical event implication. -/
theorem full_six_ratio_of_E1 (hdet : BFAbsolute.External.DosaSgall) (hshort : SixShortE1)
    (I : Instance) (hk : opt I = 6) (hprice : totalPrice I (1 / 3) = 9) : ratio I ≤ (34 / 21 : ℝ) := by
  classical
  have hf : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ) := by rw [hk, hprice]; norm_num
  obtain ⟨A⟩ := exists_full_third_matching I hf
  let E1 (π : Order I) := E1Count.E1 ((project I (thirdStock I) π).map A.code)
  let E2 (π : Order I) := bins I π = 10 ∧ 2 ≤ oldCount I π (1 / 3) ∧ maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3
  have hcap (π : Order I) : bins I π ≤ 10 := by simpa [hk] using hdet I π
  refine full_six_of_events I hk hcap E1 E2 ?_ ?_ ?_ ?_
  · intro π hB
    by_cases hhi : (1 / 3 : ℝ) ≤ maxPrefix I π (1 / 3) (4 / 3)
    · exact Or.inl hhi
    have hlo := le_of_not_ge hhi
    by_cases hmany : 2 ≤ oldCount I π (1 / 3)
    · have hr := full_third_six_long_low_peak I π hprice hk hB hmany hlo
      exact Or.inr (Or.inr ⟨hr.2.2.2.2.le, hB, hmany, hlo⟩)
    have hold : oldCount I π (1 / 3) = 1 := by
      by_contra hn
      have hz := oldCount_zero_implies_cut_zero I π (1 / 3) (by omega)
      have hb := empty_cut_bound I π (1 / 3) hz
      rw [hB, hprice] at hb
      norm_num at hb
    exact Or.inr (Or.inl (hshort I A π hk hprice hB hold hlo))
  · have h := full_six_peak_mean_le I hk hf
    norm_num at h ⊢
    exact h
  · exact (full_third_E1_score_mean_six A hk).le
  · have hScore : eventScore E2 = fun π => if bins I π = 10 ∧ 2 ≤ oldCount I π (1 / 3) ∧
        maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3 then (1 : ℝ) else 0 := by
      funext π
      unfold eventScore
      by_cases h : bins I π = 10 ∧ 2 ≤ oldCount I π (1 / 3) ∧
          maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3 <;> simp [E2, h]
    rw [hScore]
    exact full_third_six_low_peak_E2_mean_le I hprice hk

end BFAbsolute.Head
