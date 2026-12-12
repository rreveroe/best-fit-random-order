import BFAbsolute.Cert.TailIntervals.a01_84_94.Rows084

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_84_94

open BFAbsolute.Cert.TailIntervalBlocks

theorem covers : ∀ i : Fin 1000, 84 ≤ i.val → i.val < 94 → ∃ c, RowOK .a01 i .r3 c :=
  BFAbsolute.Cert.TailIntervals.a01_84_94.Rows084.rows

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_84_94
