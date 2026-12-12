import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows597
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows621
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows645
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows669
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows693
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows717
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows741
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows765
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows789
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows813
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows837
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows861
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows885
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows909
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows933
import BFAbsolute.Cert.TailIntervals.a01_597_976.Rows957

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_597_976

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 597 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_597_976.Rows597.rows BFAbsolute.Cert.TailIntervals.a01_597_976.Rows621.rows

private theorem combined2 : BlockRows .a01 597 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows645.rows

private theorem combined3 : BlockRows .a01 597 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows669.rows

private theorem combined4 : BlockRows .a01 597 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows693.rows

private theorem combined5 : BlockRows .a01 597 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows717.rows

private theorem combined6 : BlockRows .a01 597 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows741.rows

private theorem combined7 : BlockRows .a01 597 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows765.rows

private theorem combined8 : BlockRows .a01 597 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows789.rows

private theorem combined9 : BlockRows .a01 597 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows813.rows

private theorem combined10 : BlockRows .a01 597 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows837.rows

private theorem combined11 : BlockRows .a01 597 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows861.rows

private theorem combined12 : BlockRows .a01 597 312 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows885.rows

private theorem combined13 : BlockRows .a01 597 336 :=
  BlockRows.append combined12 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows909.rows

private theorem combined14 : BlockRows .a01 597 360 :=
  BlockRows.append combined13 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows933.rows

private theorem combined15 : BlockRows .a01 597 379 :=
  BlockRows.append combined14 BFAbsolute.Cert.TailIntervals.a01_597_976.Rows957.rows

theorem covers : ∀ i : Fin 1000, 597 ≤ i.val → i.val < 976 → ∃ c, RowOK .a01 i .r3 c :=
  combined15

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_597_976
