import BFAbsolute.Cert.TailIntervals.a14_246_368.Rows246
import BFAbsolute.Cert.TailIntervals.a14_246_368.Rows270
import BFAbsolute.Cert.TailIntervals.a14_246_368.Rows294
import BFAbsolute.Cert.TailIntervals.a14_246_368.Rows318
import BFAbsolute.Cert.TailIntervals.a14_246_368.Rows342
import BFAbsolute.Cert.TailIntervals.a14_246_368.Rows366

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_246_368

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a14 246 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a14_246_368.Rows246.rows BFAbsolute.Cert.TailIntervals.a14_246_368.Rows270.rows

private theorem combined2 : BlockRows .a14 246 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a14_246_368.Rows294.rows

private theorem combined3 : BlockRows .a14 246 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a14_246_368.Rows318.rows

private theorem combined4 : BlockRows .a14 246 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a14_246_368.Rows342.rows

private theorem combined5 : BlockRows .a14 246 122 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a14_246_368.Rows366.rows

theorem covers : ∀ i : Fin 1000, 246 ≤ i.val → i.val < 368 → ∃ c, RowOK .a14 i .r3 c :=
  combined5

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_246_368
