import BFAbsolute.Cert.TailIntervals.a01_121_131.Rows121

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_121_131

open BFAbsolute.Cert.TailIntervalBlocks

theorem covers : ∀ i : Fin 1000, 121 ≤ i.val → i.val < 131 → ∃ c, RowOK .a01 i .r3 c :=
  BFAbsolute.Cert.TailIntervals.a01_121_131.Rows121.rows

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_121_131
