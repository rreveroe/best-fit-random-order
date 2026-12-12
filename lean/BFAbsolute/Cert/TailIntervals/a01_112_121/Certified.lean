import BFAbsolute.Cert.TailIntervals.a01_112_121.Rows112

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_112_121

open BFAbsolute.Cert.TailIntervalBlocks

theorem covers : ∀ i : Fin 1000, 112 ≤ i.val → i.val < 121 → ∃ c, RowOK .a01 i .r3 c :=
  BFAbsolute.Cert.TailIntervals.a01_112_121.Rows112.rows

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_112_121
