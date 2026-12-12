import BFAbsolute.Cert.TailIntervals.a917_0_615.Certified
import BFAbsolute.Cert.TailIntervals.a917_615_959.Certified
import BFAbsolute.Cert.TailIntervals.a917_959_965.Certified
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Certified
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
open BFAbsolute.Cert.TailIntervalBlocks

namespace BFAbsolute.Cert.TailIntervals.Band_a917

private theorem through1 : BlockRows .a917 0 959 :=
  BlockRows.append (b := .a917) (lo := 0) (len₁ := 615) (len₂ := 344)
    BFAbsolute.Cert.TailIntervals.a917_0_615.covers BFAbsolute.Cert.TailIntervals.a917_615_959.covers

private theorem through2 : BlockRows .a917 0 965 :=
  BlockRows.append (b := .a917) (lo := 0) (len₁ := 959) (len₂ := 6)
    through1 BFAbsolute.Cert.TailIntervals.a917_959_965.covers

private theorem through3 : BlockRows .a917 0 1000 :=
  BlockRows.append (b := .a917) (lo := 0) (len₁ := 965) (len₂ := 35)
    through2 BFAbsolute.Cert.TailIntervals.a917_965_1000.covers

theorem rows (i : Fin 1000) : ∃ c, RowOK .a917 i .r3 c :=
  through3 i (Nat.zero_le _) i.isLt

end BFAbsolute.Cert.TailIntervals.Band_a917
