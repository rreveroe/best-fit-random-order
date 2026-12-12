import BFAbsolute.Splice.HeadCap
import BFAbsolute.Head.DosaSgallCompletion
import BFAbsolute.Head.DosaSgallNormalizedResidueLight
import BFAbsolute.Head.DosaSgallParityAuditTriple

namespace BFAbsolute

open BFShared

/-- The exact deterministic Dósa--Sgall cap on each original labelled
order. All normalization, charging, and terminal residue cases are proved. -/
theorem External.dosa_sgall : External.DosaSgall := by
  apply DosaSgall.ds_of_regular_residue
  intro I π s hN hk hmod hres _ hF
  by_contra hbad
  exact hbad (s.e3_cap_of_normalized_no_dust hN (by omega) hF
    (s.regular_residue_no_small hN hk hmod hbad hF hres))

/-- ABS-G, the frozen unconditional global absolute ratio upper bound. -/
theorem global_upper : R ≤ (34 / 21 : ℝ) := global_upper_of_cap External.dosa_sgall

end BFAbsolute
