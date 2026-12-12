import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows000
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows024
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows048
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows072
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows096
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows120
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows144
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows168
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows192
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows216
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows240
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows264
import BFAbsolute.Cert.TailIntervals.a49_0_291.Rows288

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_0_291

open BFAbsolute.Cert.TailIntervalBlocks

private theorem combined1 : BlockRows .a49 0 48 :=
  BlockRows.append BFAbsolute.Cert.TailIntervals.a49_0_291.Rows000.rows BFAbsolute.Cert.TailIntervals.a49_0_291.Rows024.rows

private theorem combined2 : BlockRows .a49 0 72 :=
  BlockRows.append combined1 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows048.rows

private theorem combined3 : BlockRows .a49 0 96 :=
  BlockRows.append combined2 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows072.rows

private theorem combined4 : BlockRows .a49 0 120 :=
  BlockRows.append combined3 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows096.rows

private theorem combined5 : BlockRows .a49 0 144 :=
  BlockRows.append combined4 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows120.rows

private theorem combined6 : BlockRows .a49 0 168 :=
  BlockRows.append combined5 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows144.rows

private theorem combined7 : BlockRows .a49 0 192 :=
  BlockRows.append combined6 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows168.rows

private theorem combined8 : BlockRows .a49 0 216 :=
  BlockRows.append combined7 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows192.rows

private theorem combined9 : BlockRows .a49 0 240 :=
  BlockRows.append combined8 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows216.rows

private theorem combined10 : BlockRows .a49 0 264 :=
  BlockRows.append combined9 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows240.rows

private theorem combined11 : BlockRows .a49 0 288 :=
  BlockRows.append combined10 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows264.rows

private theorem combined12 : BlockRows .a49 0 291 :=
  BlockRows.append combined11 BFAbsolute.Cert.TailIntervals.a49_0_291.Rows288.rows

theorem covers : ∀ i : Fin 1000, 0 ≤ i.val → i.val < 291 → ∃ c, RowOK .a49 i .r3 c :=
  combined12

#check covers
#print axioms covers

end BFAbsolute.Cert.TailIntervals.a49_0_291
