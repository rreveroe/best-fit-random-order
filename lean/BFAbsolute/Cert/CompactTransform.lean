import BFAbsolute.Cert.CompiledWindows

namespace BFAbsolute.Cert

open BFAbsolute.Tail

def compactTransform (z : Regime) (weight : Fin 6 → ℕ) (den scale m : ℕ) : ℕ :=
  match z with
  | .r0 => evalWindow table0 weight den scale m
  | .r1 => evalWindow table1 weight den scale m
  | .r2 => evalWindow table2 weight den scale m
  | .r3 => evalWindow table3 weight den scale m
  | .r4 => evalWindow table4 weight den scale m
  | .r7 => evalWindow table7 weight den scale m

/-- ABS-T-DP. Each compact evaluator is sound after checking the complete
finite set of transitions once per regime. -/
theorem compactTransform_eq (z : Regime) (weight : Fin 6 → ℕ) (den scale m : ℕ) :
    compactTransform z weight den scale m =
      transformUp weight den scale (tableStep z) m WaitingBits.empty := by
  cases z
  · exact evalWindow_eq table0 _ table0_sound _ _ _ _
  · exact evalWindow_eq table1 _ table1_sound _ _ _ _
  · exact evalWindow_eq table2 _ table2_sound _ _ _ _
  · exact evalWindow_eq table3 _ table3_sound _ _ _ _
  · exact evalWindow_eq table4 _ table4_sound _ _ _ _
  · exact evalWindow_eq table7 _ table7_sound _ _ _ _

end BFAbsolute.Cert
