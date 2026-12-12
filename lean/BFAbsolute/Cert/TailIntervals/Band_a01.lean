import BFAbsolute.Cert.TailIntervals.a01_0_51.Certified
import BFAbsolute.Cert.TailIntervals.a01_51_71.Certified
import BFAbsolute.Cert.TailIntervals.a01_71_84.Certified
import BFAbsolute.Cert.TailIntervals.a01_84_94.Certified
import BFAbsolute.Cert.TailIntervals.a01_94_103.Certified
import BFAbsolute.Cert.TailIntervals.a01_103_112.Certified
import BFAbsolute.Cert.TailIntervals.a01_112_121.Certified
import BFAbsolute.Cert.TailIntervals.a01_121_131.Certified
import BFAbsolute.Cert.TailIntervals.a01_131_142.Certified
import BFAbsolute.Cert.TailIntervals.a01_142_156.Certified
import BFAbsolute.Cert.TailIntervals.a01_156_174.Certified
import BFAbsolute.Cert.TailIntervals.a01_174_199.Certified
import BFAbsolute.Cert.TailIntervals.a01_199_236.Certified
import BFAbsolute.Cert.TailIntervals.a01_236_296.Certified
import BFAbsolute.Cert.TailIntervals.a01_296_399.Certified
import BFAbsolute.Cert.TailIntervals.a01_399_597.Certified
import BFAbsolute.Cert.TailIntervals.a01_597_976.Certified
import BFAbsolute.Cert.TailIntervals.a01_976_991.Certified
import BFAbsolute.Cert.TailIntervals.a01_991_997.Certified
import BFAbsolute.Cert.TailIntervals.a01_997_1000.Certified
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
open BFAbsolute.Cert.TailIntervalBlocks

namespace BFAbsolute.Cert.TailIntervals.Band_a01

private theorem through1 : BlockRows .a01 0 71 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 51) (len₂ := 20)
    BFAbsolute.Cert.TailIntervals.a01_0_51.covers BFAbsolute.Cert.TailIntervals.a01_51_71.covers

private theorem through2 : BlockRows .a01 0 84 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 71) (len₂ := 13)
    through1 BFAbsolute.Cert.TailIntervals.a01_71_84.covers

private theorem through3 : BlockRows .a01 0 94 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 84) (len₂ := 10)
    through2 BFAbsolute.Cert.TailIntervals.a01_84_94.covers

private theorem through4 : BlockRows .a01 0 103 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 94) (len₂ := 9)
    through3 BFAbsolute.Cert.TailIntervals.a01_94_103.covers

private theorem through5 : BlockRows .a01 0 112 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 103) (len₂ := 9)
    through4 BFAbsolute.Cert.TailIntervals.a01_103_112.covers

private theorem through6 : BlockRows .a01 0 121 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 112) (len₂ := 9)
    through5 BFAbsolute.Cert.TailIntervals.a01_112_121.covers

private theorem through7 : BlockRows .a01 0 131 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 121) (len₂ := 10)
    through6 BFAbsolute.Cert.TailIntervals.a01_121_131.covers

private theorem through8 : BlockRows .a01 0 142 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 131) (len₂ := 11)
    through7 BFAbsolute.Cert.TailIntervals.a01_131_142.covers

private theorem through9 : BlockRows .a01 0 156 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 142) (len₂ := 14)
    through8 BFAbsolute.Cert.TailIntervals.a01_142_156.covers

private theorem through10 : BlockRows .a01 0 174 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 156) (len₂ := 18)
    through9 BFAbsolute.Cert.TailIntervals.a01_156_174.covers

private theorem through11 : BlockRows .a01 0 199 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 174) (len₂ := 25)
    through10 BFAbsolute.Cert.TailIntervals.a01_174_199.covers

private theorem through12 : BlockRows .a01 0 236 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 199) (len₂ := 37)
    through11 BFAbsolute.Cert.TailIntervals.a01_199_236.covers

private theorem through13 : BlockRows .a01 0 296 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 236) (len₂ := 60)
    through12 BFAbsolute.Cert.TailIntervals.a01_236_296.covers

private theorem through14 : BlockRows .a01 0 399 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 296) (len₂ := 103)
    through13 BFAbsolute.Cert.TailIntervals.a01_296_399.covers

private theorem through15 : BlockRows .a01 0 597 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 399) (len₂ := 198)
    through14 BFAbsolute.Cert.TailIntervals.a01_399_597.covers

private theorem through16 : BlockRows .a01 0 976 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 597) (len₂ := 379)
    through15 BFAbsolute.Cert.TailIntervals.a01_597_976.covers

private theorem through17 : BlockRows .a01 0 991 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 976) (len₂ := 15)
    through16 BFAbsolute.Cert.TailIntervals.a01_976_991.covers

private theorem through18 : BlockRows .a01 0 997 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 991) (len₂ := 6)
    through17 BFAbsolute.Cert.TailIntervals.a01_991_997.covers

private theorem through19 : BlockRows .a01 0 1000 :=
  BlockRows.append (b := .a01) (lo := 0) (len₁ := 997) (len₂ := 3)
    through18 BFAbsolute.Cert.TailIntervals.a01_997_1000.covers

theorem rows (i : Fin 1000) : ∃ c, RowOK .a01 i .r3 c :=
  through19 i (Nat.zero_le _) i.isLt

end BFAbsolute.Cert.TailIntervals.Band_a01
