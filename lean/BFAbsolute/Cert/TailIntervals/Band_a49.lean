import BFAbsolute.Cert.TailIntervals.a49_0_291.Certified
import BFAbsolute.Cert.TailIntervals.a49_291_656.Certified
import BFAbsolute.Cert.TailIntervals.a49_656_975.Certified
import BFAbsolute.Cert.TailIntervals.a49_975_981.Certified
import BFAbsolute.Cert.TailIntervals.a49_981_1000.Certified
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
open BFAbsolute.Cert.TailIntervalBlocks

namespace BFAbsolute.Cert.TailIntervals.Band_a49

private theorem through1 : BlockRows .a49 0 656 :=
  BlockRows.append (b := .a49) (lo := 0) (len₁ := 291) (len₂ := 365)
    BFAbsolute.Cert.TailIntervals.a49_0_291.covers BFAbsolute.Cert.TailIntervals.a49_291_656.covers

private theorem through2 : BlockRows .a49 0 975 :=
  BlockRows.append (b := .a49) (lo := 0) (len₁ := 656) (len₂ := 319)
    through1 BFAbsolute.Cert.TailIntervals.a49_656_975.covers

private theorem through3 : BlockRows .a49 0 981 :=
  BlockRows.append (b := .a49) (lo := 0) (len₁ := 975) (len₂ := 6)
    through2 BFAbsolute.Cert.TailIntervals.a49_975_981.covers

private theorem through4 : BlockRows .a49 0 1000 :=
  BlockRows.append (b := .a49) (lo := 0) (len₁ := 981) (len₂ := 19)
    through3 BFAbsolute.Cert.TailIntervals.a49_981_1000.covers

theorem rows (i : Fin 1000) : ∃ c, RowOK .a49 i .r3 c :=
  through4 i (Nat.zero_le _) i.isLt

end BFAbsolute.Cert.TailIntervals.Band_a49
