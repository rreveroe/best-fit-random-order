import BFAbsolute.Cert.TailIntervals.a14_0_102.Certified
import BFAbsolute.Cert.TailIntervals.a14_102_167.Certified
import BFAbsolute.Cert.TailIntervals.a14_167_246.Certified
import BFAbsolute.Cert.TailIntervals.a14_246_368.Certified
import BFAbsolute.Cert.TailIntervals.a14_368_592.Certified
import BFAbsolute.Cert.TailIntervals.a14_592_985.Certified
import BFAbsolute.Cert.TailIntervals.a14_985_991.Certified
import BFAbsolute.Cert.TailIntervals.a14_991_1000.Certified
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
open BFAbsolute.Cert.TailIntervalBlocks

namespace BFAbsolute.Cert.TailIntervals.Band_a14

private theorem through1 : BlockRows .a14 0 167 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 102) (len₂ := 65)
    BFAbsolute.Cert.TailIntervals.a14_0_102.covers BFAbsolute.Cert.TailIntervals.a14_102_167.covers

private theorem through2 : BlockRows .a14 0 246 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 167) (len₂ := 79)
    through1 BFAbsolute.Cert.TailIntervals.a14_167_246.covers

private theorem through3 : BlockRows .a14 0 368 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 246) (len₂ := 122)
    through2 BFAbsolute.Cert.TailIntervals.a14_246_368.covers

private theorem through4 : BlockRows .a14 0 592 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 368) (len₂ := 224)
    through3 BFAbsolute.Cert.TailIntervals.a14_368_592.covers

private theorem through5 : BlockRows .a14 0 985 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 592) (len₂ := 393)
    through4 BFAbsolute.Cert.TailIntervals.a14_592_985.covers

private theorem through6 : BlockRows .a14 0 991 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 985) (len₂ := 6)
    through5 BFAbsolute.Cert.TailIntervals.a14_985_991.covers

private theorem through7 : BlockRows .a14 0 1000 :=
  BlockRows.append (b := .a14) (lo := 0) (len₁ := 991) (len₂ := 9)
    through6 BFAbsolute.Cert.TailIntervals.a14_991_1000.covers

theorem rows (i : Fin 1000) : ∃ c, RowOK .a14 i .r3 c :=
  through7 i (Nat.zero_le _) i.isLt

end BFAbsolute.Cert.TailIntervals.Band_a14
