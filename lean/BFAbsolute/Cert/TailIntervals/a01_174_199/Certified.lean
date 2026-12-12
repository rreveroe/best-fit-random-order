import BFAbsolute.Cert.TailIntervals.a01_174_199.Rows174
import BFAbsolute.Cert.TailIntervals.a01_174_199.Rows198

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_174_199

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 174 25 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_174_199.Rows174.rows BFAbsolute.Cert.TailIntervals.a01_174_199.Rows198.rows

theorem covers : ∀ i : Fin 1000, 174 ≤ i.val → i.val < 199 → ∃ c, RowOK .a01 i .r3 c :=
  combined1

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_174_199
