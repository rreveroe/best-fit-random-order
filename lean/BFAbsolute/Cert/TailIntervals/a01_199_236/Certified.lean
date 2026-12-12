import BFAbsolute.Cert.TailIntervals.a01_199_236.Rows199
import BFAbsolute.Cert.TailIntervals.a01_199_236.Rows223

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_199_236

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 199 37 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_199_236.Rows199.rows BFAbsolute.Cert.TailIntervals.a01_199_236.Rows223.rows

theorem covers : ∀ i : Fin 1000, 199 ≤ i.val → i.val < 236 → ∃ c, RowOK .a01 i .r3 c :=
  combined1

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_199_236
