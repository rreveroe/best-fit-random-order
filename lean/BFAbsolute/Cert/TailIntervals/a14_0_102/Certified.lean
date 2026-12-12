import BFAbsolute.Cert.TailIntervals.a14_0_102.Rows000
import BFAbsolute.Cert.TailIntervals.a14_0_102.Rows024
import BFAbsolute.Cert.TailIntervals.a14_0_102.Rows048
import BFAbsolute.Cert.TailIntervals.a14_0_102.Rows072
import BFAbsolute.Cert.TailIntervals.a14_0_102.Rows096

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_0_102

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a14 0 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a14_0_102.Rows000.rows BFAbsolute.Cert.TailIntervals.a14_0_102.Rows024.rows

private theorem combined2 : BlockRows .a14 0 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a14_0_102.Rows048.rows

private theorem combined3 : BlockRows .a14 0 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a14_0_102.Rows072.rows

private theorem combined4 : BlockRows .a14 0 102 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a14_0_102.Rows096.rows

theorem covers : ∀ i : Fin 1000, 0 ≤ i.val → i.val < 102 → ∃ c, RowOK .a14 i .r3 c :=
  combined4

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_0_102
