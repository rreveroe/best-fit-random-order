import BFAbsolute.Cert.TailIntervals.a14_991_1000.Rows991

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_991_1000

open BFAbsolute.Cert.TailIntervalBlocks

theorem covers : ∀ i : Fin 1000, 991 ≤ i.val → i.val < 1000 → ∃ c, RowOK .a14 i .r3 c :=
  BFAbsolute.Cert.TailIntervals.a14_991_1000.Rows991.rows

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_991_1000
