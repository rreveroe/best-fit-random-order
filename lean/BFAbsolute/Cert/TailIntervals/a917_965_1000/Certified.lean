import BFAbsolute.Cert.TailIntervals.a917_965_1000.Rows965
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Rows989

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_965_1000

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a917 965 35 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a917_965_1000.Rows965.rows BFAbsolute.Cert.TailIntervals.a917_965_1000.Rows989.rows

theorem covers : ∀ i : Fin 1000, 965 ≤ i.val → i.val < 1000 → ∃ c, RowOK .a917 i .r3 c :=
  combined1

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a917_965_1000
