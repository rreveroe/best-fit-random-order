import BFAbsolute.Cert.TailIntervals.a01_236_296.Rows236
import BFAbsolute.Cert.TailIntervals.a01_236_296.Rows260
import BFAbsolute.Cert.TailIntervals.a01_236_296.Rows284

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_236_296

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 236 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_236_296.Rows236.rows BFAbsolute.Cert.TailIntervals.a01_236_296.Rows260.rows

private theorem combined2 : BlockRows .a01 236 60 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a01_236_296.Rows284.rows

theorem covers : ∀ i : Fin 1000, 236 ≤ i.val → i.val < 296 → ∃ c, RowOK .a01 i .r3 c :=
  combined2

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_236_296
