import BFAbsolute.Cert.TailIntervals.a01_296_399.Rows296
import BFAbsolute.Cert.TailIntervals.a01_296_399.Rows320
import BFAbsolute.Cert.TailIntervals.a01_296_399.Rows344
import BFAbsolute.Cert.TailIntervals.a01_296_399.Rows368
import BFAbsolute.Cert.TailIntervals.a01_296_399.Rows392

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_296_399

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a01 296 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a01_296_399.Rows296.rows BFAbsolute.Cert.TailIntervals.a01_296_399.Rows320.rows

private theorem combined2 : BlockRows .a01 296 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a01_296_399.Rows344.rows

private theorem combined3 : BlockRows .a01 296 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a01_296_399.Rows368.rows

private theorem combined4 : BlockRows .a01 296 103 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a01_296_399.Rows392.rows

theorem covers : ∀ i : Fin 1000, 296 ≤ i.val → i.val < 399 → ∃ c, RowOK .a01 i .r3 c :=
  combined4

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a01_296_399
