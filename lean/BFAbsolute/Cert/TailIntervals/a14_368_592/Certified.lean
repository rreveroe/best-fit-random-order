import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows368
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows392
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows416
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows440
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows464
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows488
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows512
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows536
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows560
import BFAbsolute.Cert.TailIntervals.a14_368_592.Rows584

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_368_592

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a14 368 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a14_368_592.Rows368.rows BFAbsolute.Cert.TailIntervals.a14_368_592.Rows392.rows

private theorem combined2 : BlockRows .a14 368 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows416.rows

private theorem combined3 : BlockRows .a14 368 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows440.rows

private theorem combined4 : BlockRows .a14 368 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows464.rows

private theorem combined5 : BlockRows .a14 368 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows488.rows

private theorem combined6 : BlockRows .a14 368 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows512.rows

private theorem combined7 : BlockRows .a14 368 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows536.rows

private theorem combined8 : BlockRows .a14 368 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows560.rows

private theorem combined9 : BlockRows .a14 368 224 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a14_368_592.Rows584.rows

theorem covers : ∀ i : Fin 1000, 368 ≤ i.val → i.val < 592 → ∃ c, RowOK .a14 i .r3 c :=
  combined9

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_368_592
