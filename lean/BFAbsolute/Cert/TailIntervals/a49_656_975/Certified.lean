import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows656
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows680
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows704
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows728
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows752
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows776
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows800
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows824
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows848
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows872
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows896
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows920
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows944
import BFAbsolute.Cert.TailIntervals.a49_656_975.Rows968

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_656_975

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a49 656 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a49_656_975.Rows656.rows BFAbsolute.Cert.TailIntervals.a49_656_975.Rows680.rows

private theorem combined2 : BlockRows .a49 656 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows704.rows

private theorem combined3 : BlockRows .a49 656 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows728.rows

private theorem combined4 : BlockRows .a49 656 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows752.rows

private theorem combined5 : BlockRows .a49 656 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows776.rows

private theorem combined6 : BlockRows .a49 656 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows800.rows

private theorem combined7 : BlockRows .a49 656 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows824.rows

private theorem combined8 : BlockRows .a49 656 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows848.rows

private theorem combined9 : BlockRows .a49 656 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows872.rows

private theorem combined10 : BlockRows .a49 656 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows896.rows

private theorem combined11 : BlockRows .a49 656 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows920.rows

private theorem combined12 : BlockRows .a49 656 312 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows944.rows

private theorem combined13 : BlockRows .a49 656 319 :=
  BlockRows.append combined12 BFAbsolute.Cert.TailIntervals.a49_656_975.Rows968.rows

theorem covers : ∀ i : Fin 1000, 656 ≤ i.val → i.val < 975 → ∃ c, RowOK .a49 i .r3 c :=
  combined13

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a49_656_975
