import BFAbsolute.Cert.TailIntervals.a14_102_167.Rows102
import BFAbsolute.Cert.TailIntervals.a14_102_167.Rows126
import BFAbsolute.Cert.TailIntervals.a14_102_167.Rows150

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_102_167

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a14 102 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a14_102_167.Rows102.rows BFAbsolute.Cert.TailIntervals.a14_102_167.Rows126.rows

private theorem combined2 : BlockRows .a14 102 65 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a14_102_167.Rows150.rows

theorem covers : ∀ i : Fin 1000, 102 ≤ i.val → i.val < 167 → ∃ c, RowOK .a14 i .r3 c :=
  combined2

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a14_102_167
