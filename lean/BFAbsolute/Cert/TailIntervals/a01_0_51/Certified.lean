import BFAbsolute.Cert.TailIntervals.a01_0_51.Rows000
import BFAbsolute.Cert.TailIntervals.a01_0_51.Rows024
import BFAbsolute.Cert.TailIntervals.a01_0_51.Rows048

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_0_51

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 0 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_0_51.Rows000.rows BFAbsolute.Cert.TailIntervals.a01_0_51.Rows024.rows

private theorem combined2 : BlockRows .a01 0 51 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a01_0_51.Rows048.rows

theorem covers : ∀ i : Fin 1000, 0 ≤ i.val → i.val < 51 → ∃ c, RowOK .a01 i .r3 c :=
  combined2

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_0_51
