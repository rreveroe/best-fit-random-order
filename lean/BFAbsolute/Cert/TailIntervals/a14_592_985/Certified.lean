import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows592
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows616
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows640
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows664
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows688
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows712
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows736
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows760
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows784
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows808
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows832
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows856
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows880
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows904
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows928
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows952
import BFAbsolute.Cert.TailIntervals.a14_592_985.Rows976

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_592_985

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a14 592 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a14_592_985.Rows592.rows BFAbsolute.Cert.TailIntervals.a14_592_985.Rows616.rows

private theorem combined2 : BlockRows .a14 592 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows640.rows

private theorem combined3 : BlockRows .a14 592 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows664.rows

private theorem combined4 : BlockRows .a14 592 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows688.rows

private theorem combined5 : BlockRows .a14 592 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows712.rows

private theorem combined6 : BlockRows .a14 592 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows736.rows

private theorem combined7 : BlockRows .a14 592 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows760.rows

private theorem combined8 : BlockRows .a14 592 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows784.rows

private theorem combined9 : BlockRows .a14 592 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows808.rows

private theorem combined10 : BlockRows .a14 592 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows832.rows

private theorem combined11 : BlockRows .a14 592 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows856.rows

private theorem combined12 : BlockRows .a14 592 312 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows880.rows

private theorem combined13 : BlockRows .a14 592 336 :=
  BlockRows.append combined12 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows904.rows

private theorem combined14 : BlockRows .a14 592 360 :=
  BlockRows.append combined13 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows928.rows

private theorem combined15 : BlockRows .a14 592 384 :=
  BlockRows.append combined14 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows952.rows

private theorem combined16 : BlockRows .a14 592 393 :=
  BlockRows.append combined15 BFAbsolute.Cert.TailIntervals.a14_592_985.Rows976.rows

theorem covers : ∀ i : Fin 1000, 592 ≤ i.val → i.val < 985 → ∃ c, RowOK .a14 i .r3 c :=
  combined16

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_592_985
