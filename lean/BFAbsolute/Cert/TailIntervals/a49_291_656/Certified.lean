import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows291
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows315
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows339
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows363
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows387
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows411
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows435
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows459
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows483
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows507
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows531
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows555
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows579
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows603
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows627
import BFAbsolute.Cert.TailIntervals.a49_291_656.Rows651

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_291_656

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a49 291 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a49_291_656.Rows291.rows BFAbsolute.Cert.TailIntervals.a49_291_656.Rows315.rows

private theorem combined2 : BlockRows .a49 291 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows339.rows

private theorem combined3 : BlockRows .a49 291 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows363.rows

private theorem combined4 : BlockRows .a49 291 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows387.rows

private theorem combined5 : BlockRows .a49 291 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows411.rows

private theorem combined6 : BlockRows .a49 291 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows435.rows

private theorem combined7 : BlockRows .a49 291 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows459.rows

private theorem combined8 : BlockRows .a49 291 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows483.rows

private theorem combined9 : BlockRows .a49 291 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows507.rows

private theorem combined10 : BlockRows .a49 291 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows531.rows

private theorem combined11 : BlockRows .a49 291 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows555.rows

private theorem combined12 : BlockRows .a49 291 312 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows579.rows

private theorem combined13 : BlockRows .a49 291 336 :=
  BlockRows.append combined12 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows603.rows

private theorem combined14 : BlockRows .a49 291 360 :=
  BlockRows.append combined13 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows627.rows

private theorem combined15 : BlockRows .a49 291 365 :=
  BlockRows.append combined14 BFAbsolute.Cert.TailIntervals.a49_291_656.Rows651.rows

theorem covers : ∀ i : Fin 1000, 291 ≤ i.val → i.val < 656 → ∃ c, RowOK .a49 i .r3 c :=
  combined15

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a49_291_656
