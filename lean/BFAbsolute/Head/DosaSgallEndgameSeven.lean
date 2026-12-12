import BFAbsolute.Head.DosaSgallEndgame
import BFAbsolute.Head.DosaSgallSevenAssembly

namespace BFAbsolute.DosaSgall

/-- The exact independent OPT-seven case, including the restricted parity
argument for two-items after the first regular bin. -/
theorem seven_normalized_cap : SevenNormalizedCap :=
  fun _ _ s hN hk => s.seven_no_violation hN hk

/-- The real deterministic cap now reduces only to the ordinary weight
charge at OPT at least eight and the large residue-seven endgame. -/
theorem ds_of_weight_and_large_residue (hCharge : NormalizedWeightCharge)
    (hResidue : NormalizedLargeResidueCap) : BFAbsolute.External.DosaSgall :=
  ds_of_normalized_endgames seven_normalized_cap hCharge hResidue

end BFAbsolute.DosaSgall
