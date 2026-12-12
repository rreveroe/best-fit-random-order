import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows000
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows024
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows048
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows072
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows096
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows120
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows144
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows168
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows192
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows216
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows240
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows264
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows288
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows312
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows336
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows360
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows384
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows408
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows432
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows456
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows480
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows504
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows528
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows552
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows576
import BFAbsolute.Cert.TailIntervals.a917_0_615.Rows600

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_0_615

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a917 0 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a917_0_615.Rows000.rows BFAbsolute.Cert.TailIntervals.a917_0_615.Rows024.rows

private theorem combined2 : BlockRows .a917 0 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows048.rows

private theorem combined3 : BlockRows .a917 0 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows072.rows

private theorem combined4 : BlockRows .a917 0 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows096.rows

private theorem combined5 : BlockRows .a917 0 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows120.rows

private theorem combined6 : BlockRows .a917 0 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows144.rows

private theorem combined7 : BlockRows .a917 0 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows168.rows

private theorem combined8 : BlockRows .a917 0 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows192.rows

private theorem combined9 : BlockRows .a917 0 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows216.rows

private theorem combined10 : BlockRows .a917 0 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows240.rows

private theorem combined11 : BlockRows .a917 0 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows264.rows

private theorem combined12 : BlockRows .a917 0 312 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows288.rows

private theorem combined13 : BlockRows .a917 0 336 :=
  BlockRows.append combined12 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows312.rows

private theorem combined14 : BlockRows .a917 0 360 :=
  BlockRows.append combined13 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows336.rows

private theorem combined15 : BlockRows .a917 0 384 :=
  BlockRows.append combined14 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows360.rows

private theorem combined16 : BlockRows .a917 0 408 :=
  BlockRows.append combined15 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows384.rows

private theorem combined17 : BlockRows .a917 0 432 :=
  BlockRows.append combined16 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows408.rows

private theorem combined18 : BlockRows .a917 0 456 :=
  BlockRows.append combined17 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows432.rows

private theorem combined19 : BlockRows .a917 0 480 :=
  BlockRows.append combined18 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows456.rows

private theorem combined20 : BlockRows .a917 0 504 :=
  BlockRows.append combined19 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows480.rows

private theorem combined21 : BlockRows .a917 0 528 :=
  BlockRows.append combined20 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows504.rows

private theorem combined22 : BlockRows .a917 0 552 :=
  BlockRows.append combined21 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows528.rows

private theorem combined23 : BlockRows .a917 0 576 :=
  BlockRows.append combined22 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows552.rows

private theorem combined24 : BlockRows .a917 0 600 :=
  BlockRows.append combined23 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows576.rows

private theorem combined25 : BlockRows .a917 0 615 :=
  BlockRows.append combined24 BFAbsolute.Cert.TailIntervals.a917_0_615.Rows600.rows

theorem covers : ∀ i : Fin 1000, 0 ≤ i.val → i.val < 615 → ∃ c, RowOK .a917 i .r3 c :=
  combined25

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a917_0_615
