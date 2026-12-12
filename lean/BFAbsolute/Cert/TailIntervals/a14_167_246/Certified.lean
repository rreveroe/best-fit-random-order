import BFAbsolute.Cert.TailIntervals.a14_167_246.Rows167
import BFAbsolute.Cert.TailIntervals.a14_167_246.Rows191
import BFAbsolute.Cert.TailIntervals.a14_167_246.Rows215
import BFAbsolute.Cert.TailIntervals.a14_167_246.Rows239

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_167_246

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a14 167 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a14_167_246.Rows167.rows BFAbsolute.Cert.TailIntervals.a14_167_246.Rows191.rows

private theorem combined2 : BlockRows .a14 167 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a14_167_246.Rows215.rows

private theorem combined3 : BlockRows .a14 167 79 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a14_167_246.Rows239.rows

theorem covers : ∀ i : Fin 1000, 167 ≤ i.val → i.val < 246 → ∃ c, RowOK .a14 i .r3 c :=
  combined3

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_167_246
