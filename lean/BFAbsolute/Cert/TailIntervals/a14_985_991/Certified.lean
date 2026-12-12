import BFAbsolute.Cert.TailIntervals.a14_985_991.Rows985

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_985_991

open BFAbsolute.Cert.TailIntervalBlocks

theorem covers : ∀ i : Fin 1000, 985 ≤ i.val → i.val < 991 → ∃ c, RowOK .a14 i .r3 c :=
  BFAbsolute.Cert.TailIntervals.a14_985_991.Rows985.rows

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_985_991
