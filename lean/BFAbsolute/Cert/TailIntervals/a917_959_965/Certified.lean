import BFAbsolute.Cert.TailIntervals.a917_959_965.Rows959

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_959_965

open BFAbsolute.Cert.TailIntervalBlocks

theorem covers : ∀ i : Fin 1000, 959 ≤ i.val → i.val < 965 → ∃ c, RowOK .a917 i .r3 c :=
  BFAbsolute.Cert.TailIntervals.a917_959_965.Rows959.rows

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a917_959_965
