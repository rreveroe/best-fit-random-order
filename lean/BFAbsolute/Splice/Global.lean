import BFAbsolute.Prefix.Clip
import Mathlib.Tactic.IntervalCases

namespace BFAbsolute

open BFShared BFAbsolute.Prefix

namespace External

/-- Dósa--Sgall, ICALP 2014, Theorem 4.13. This is an explicit input type,
not a postulate or a proved import. -/
def DosaSgall : Prop := ∀ (I : Instance) (π : Order I), bins I π ≤ (17 * opt I) / 10

/-- The local uniform three-bin lemma, in expected bins rather than ratio form. -/
def ThreeBins : Prop := ∀ I : Instance, opt I = 3 → expectedBins I ≤ (24 / 5 : ℝ)

end External

theorem small_ratio_of_dosaSgall (h : External.DosaSgall) (I : Instance)
    (hk : opt I = 1 ∨ opt I = 2 ∨ opt I = 4 ∨ opt I = 5 ∨ opt I = 7) :
    ratio I ≤ (34 / 21 : ℝ) := by
  have hb := permMean_le I (fun π => (bins I π : ℝ)) (((17 * opt I) / 10 : ℕ) : ℝ)
    (fun π => by
      change (bins I π : ℝ) ≤ (((17 * opt I) / 10 : ℕ) : ℝ)
      exact_mod_cast h I π)
  have ho : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
  apply (div_le_iff₀ ho).mpr
  change expectedBins I ≤ _ at hb
  refine hb.trans ?_
  rcases hk with hk | hk | hk | hk | hk <;> rw [hk] <;> norm_num

/-- Conditional global splice. Only the scale arithmetic and supremum steps are
proved here; the types of all missing mathematical inputs remain visible. -/
theorem global_upper_of_parts (hdet : External.DosaSgall) (hthree : External.ThreeBins)
    (hsix : ∀ I : Instance, opt I = 6 → ratio I ≤ (34 / 21 : ℝ))
    (height : ∀ I : Instance, opt I = 8 → ratio I ≤ (34 / 21 : ℝ))
    (hnine : ∀ I : Instance, 9 ≤ opt I → opt I ≤ 14 → ratio I ≤ (809 / 500 : ℝ))
    (hdrift : ∀ I : Instance, permMean I (clipped I 0) ≤ driftCost 0) : R ≤ (34 / 21 : ℝ) := by
  apply R_le
  intro k hk
  apply up_le hk
  intro I hI
  by_cases hbig : 15 ≤ k
  · have hb : 15 ≤ opt I := by rwa [hI]
    exact (ratio_le_large_of_drift I hb (hdrift I)).trans (by norm_num)
  by_cases hmid : 9 ≤ k
  · exact (hnine I (by rwa [hI]) (by omega)).trans (by norm_num)
  interval_cases k
  · exact small_ratio_of_dosaSgall hdet I (Or.inl hI)
  · exact small_ratio_of_dosaSgall hdet I (Or.inr (Or.inl hI))
  · have h := hthree I hI
    have hp : (0 : ℝ) < (opt I : ℝ) := by rw [hI]; norm_num
    apply (div_le_iff₀ hp).mpr
    rw [hI]
    exact h.trans (by norm_num)
  · exact small_ratio_of_dosaSgall hdet I (Or.inr (Or.inr (Or.inl hI)))
  · exact small_ratio_of_dosaSgall hdet I (Or.inr (Or.inr (Or.inr (Or.inl hI))))
  · exact hsix I hI
  · exact small_ratio_of_dosaSgall hdet I (Or.inr (Or.inr (Or.inr (Or.inr hI))))
  · exact height I hI

end BFAbsolute
