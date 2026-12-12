import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows615
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows639
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows663
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows687
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows711
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows735
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows759
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows783
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows807
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows831
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows855
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows879
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows903
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows927
import BFAbsolute.Cert.TailIntervals.a917_615_959.Rows951

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_615_959

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a917 615 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a917_615_959.Rows615.rows BFAbsolute.Cert.TailIntervals.a917_615_959.Rows639.rows

private theorem combined2 : BlockRows .a917 615 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows663.rows

private theorem combined3 : BlockRows .a917 615 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows687.rows

private theorem combined4 : BlockRows .a917 615 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows711.rows

private theorem combined5 : BlockRows .a917 615 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows735.rows

private theorem combined6 : BlockRows .a917 615 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows759.rows

private theorem combined7 : BlockRows .a917 615 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows783.rows

private theorem combined8 : BlockRows .a917 615 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows807.rows

private theorem combined9 : BlockRows .a917 615 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows831.rows

private theorem combined10 : BlockRows .a917 615 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows855.rows

private theorem combined11 : BlockRows .a917 615 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows879.rows

private theorem combined12 : BlockRows .a917 615 312 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows903.rows

private theorem combined13 : BlockRows .a917 615 336 :=
  BlockRows.append combined12 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows927.rows

private theorem combined14 : BlockRows .a917 615 344 :=
  BlockRows.append combined13 BFAbsolute.Cert.TailIntervals.a917_615_959.Rows951.rows

theorem covers : ∀ i : Fin 1000, 615 ≤ i.val → i.val < 959 → ∃ c, RowOK .a917 i .r3 c :=
  combined14

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a917_615_959
