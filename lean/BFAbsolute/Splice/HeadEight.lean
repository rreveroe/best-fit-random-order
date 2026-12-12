import BFAbsolute.Splice.HeadClosed
import BFAbsolute.Head.FullEight

namespace BFAbsolute

open BFShared BFAbsolute.Cut

/-- Interim global splice: the eight-bin obligation is fully discharged by the
same explicit deterministic cap used elsewhere in the fixed global proof. -/
theorem global_upper_of_six_full_price
    (hdet : External.DosaSgall) (hthree : External.ThreeBins)
    (hsix : ∀ I : Instance, opt I = 6 → totalPrice I (1 / 3) = 9 → ratio I ≤ (34 / 21 : ℝ)) :
    R ≤ (34 / 21 : ℝ) :=
  global_upper_of_full_price_parts hdet hthree hsix (Head.full_eight_ratio hdet)

end BFAbsolute
