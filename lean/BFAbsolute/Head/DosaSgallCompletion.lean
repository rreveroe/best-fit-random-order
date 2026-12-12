import BFAbsolute.Head.DosaSgallEndgameSeven
import BFAbsolute.Head.DosaSgallFreakyEndgame
import BFAbsolute.Head.DosaSgallClassesWeightSpliceResidue

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- Proposition 4.12's required direction, now from the verified actual
normalized class trace. -/
theorem normalized_weight_charge : NormalizedWeightCharge := by
  intro I π s hN hk hbad
  rw [sum_bfWeight]
  exact (s.classified_weight_of_normalized_violation hN hk hbad).1

/-- The last regular residue-seven case in the deterministic proof. No
removed freaky case, small-OPT case, or H-coverage assumption is hidden here. -/
def NormalizedRegularResidueCap : Prop :=
  ∀ (I : Instance) (π : Order I) (s : ClassSelection I π), s.NormalizedClassTrace →
    17 ≤ opt I → opt I % 10 = 7 →
    (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10 →
    s.hBins.card = opt I → s.freakyBins = ∅ → bins I π ≤ (17 * opt I) / 10

/-- All other deterministic endgame obligations are checked. This interface
is replaced by the unconditional proof only once the regular residue case
is discharged. -/
theorem ds_of_regular_residue (hRegular : NormalizedRegularResidueCap) : BFAbsolute.External.DosaSgall := by
  apply ds_of_weight_and_large_residue normalized_weight_charge
  intro I π s hN hk hmod he
  have hbad : ¬ bins I π ≤ (17 * opt I) / 10 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
    omega
  have hsat := s.hBins_card_eq_opt_of_normalized_large_violation hN (by omega) hbad
  have hres : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10 := by
    have he' : 10 * (bins I π : ℝ) = 17 * (opt I : ℝ) + 1 := by exact_mod_cast he
    linarith only [he']
  by_cases hF : s.freakyBins.Nonempty
  · exact s.cap_freaky_large_residue_of_saturation hN hk hmod hres hsat hF
  · exact hRegular I π s hN hk hmod hres hsat (Finset.not_nonempty_iff_eq_empty.mp hF)

end BFAbsolute.DosaSgall
