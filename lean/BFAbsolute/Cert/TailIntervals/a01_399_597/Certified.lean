import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows399
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows423
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows447
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows471
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows495
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows519
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows543
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows567
import BFAbsolute.Cert.TailIntervals.a01_399_597.Rows591

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_399_597

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 399 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_399_597.Rows399.rows BFAbsolute.Cert.TailIntervals.a01_399_597.Rows423.rows

private theorem combined2 : BlockRows .a01 399 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows447.rows

private theorem combined3 : BlockRows .a01 399 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows471.rows

private theorem combined4 : BlockRows .a01 399 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows495.rows

private theorem combined5 : BlockRows .a01 399 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows519.rows

private theorem combined6 : BlockRows .a01 399 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows543.rows

private theorem combined7 : BlockRows .a01 399 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows567.rows

private theorem combined8 : BlockRows .a01 399 198 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a01_399_597.Rows591.rows

theorem covers : ∀ i : Fin 1000, 399 ≤ i.val → i.val < 597 → ∃ c, RowOK .a01 i .r3 c :=
  combined8

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_399_597
