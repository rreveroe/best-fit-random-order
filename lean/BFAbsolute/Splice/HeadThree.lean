import BFAbsolute.Splice.HeadEight
import BFAbsolute.Head.ThreeBinsReversal

namespace BFAbsolute

open BFShared BFAbsolute.Cut

/-- The three-bin result is supplied by the direct labelled proof. The
remaining assumptions are the deterministic cap and the full-price six-box
branch. Neither is silently promoted to a theorem. -/
theorem global_upper_of_cap_and_six_full_price
    (hdet : External.DosaSgall)
    (hsix : ∀ I : Instance, opt I = 6 → totalPrice I (1 / 3) = 9 → ratio I ≤ (34 / 21 : ℝ)) :
    R ≤ (34 / 21 : ℝ) :=
  global_upper_of_six_full_price hdet ThreeBins.threeBins hsix

end BFAbsolute
