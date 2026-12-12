import BFAbsolute.Head.DosaSgallNormalizedAssembly
import BFAbsolute.Head.DosaSgallStructureLowOpt
import BFAbsolute.Splice.Global

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- The genuine normalized OPT-seven obligation, not a new axiom. -/
def SevenNormalizedCap : Prop :=
  ∀ (I : Instance) (π : Order I) (s : ClassSelection I π), s.NormalizedClassTrace → opt I = 7 →
    bins I π ≤ (17 * opt I) / 10

/-- The lower half of Proposition 4.12 on a normalized violating trace. -/
def NormalizedWeightCharge : Prop :=
  ∀ (I : Instance) (π : Order I) (s : ClassSelection I π), s.NormalizedClassTrace → 8 ≤ opt I →
    (¬ bins I π ≤ (17 * opt I) / 10) →
    (bins I π : ℝ) - 1 / 5 < ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b

/-- The final modulus-seven branch with at least seventeen optimum bins. -/
def NormalizedLargeResidueCap : Prop :=
  ∀ (I : Instance) (π : Order I) (s : ClassSelection I π), s.NormalizedClassTrace →
    17 ≤ opt I → opt I % 10 = 7 → 10 * bins I π = 17 * opt I + 1 →
    bins I π ≤ (17 * opt I) / 10

/-- The deterministic endgame interface. The original real instance is
normalized only in the proof by contradiction. The weight upper bound
comes from the same chosen optimum; the arithmetic derives the residue
instead of assuming it. -/
theorem ds_of_normalized_endgames (hSeven : SevenNormalizedCap) (hCharge : NormalizedWeightCharge)
    (hResidue : NormalizedLargeResidueCap) : BFAbsolute.External.DosaSgall := by
  intro I π
  by_contra hbad
  obtain ⟨J, σ, s, _, _, hn, hN⟩ := exists_normalized_class_violation_of_real I π hbad
  have hm : 17 * opt J < 10 * bins J σ := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)] at hn
    omega
  have hk : 7 ≤ opt J := s.opt_ge_seven_of_violation hN.classPairs hN.laterRefusal hm
  by_cases h7 : opt J = 7
  · exact hn (hSeven J σ s hN h7)
  have hk8 : 8 ≤ opt J := by omega
  let W := ∑ b : Fin (bins J σ), bfWeight J σ s.d0 s.f1 b
  have hl : (bins J σ : ℝ) - 2 / 10 < W := by
    dsimp only [W]
    linarith only [hCharge J σ s hN hk8 hn]
  obtain ⟨heq, hmod⟩ := residual_of_weight (bins J σ) (opt J) W hn hl s.bins_weight_le_opt
  have hk17 : 17 ≤ opt J := by omega
  exact hn (hResidue J σ s hN hk17 hmod heq)

end BFAbsolute.DosaSgall
