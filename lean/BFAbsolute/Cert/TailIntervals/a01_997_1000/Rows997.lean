import BFAbsolute.Cert.TailIntervals.a01_997_1000.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_997_1000.Rows997

open BFAbsolute.Cert.TailIntervals.a01_997_1000 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 3 → Candidate :=
  ( #v[⟨(21646932273 / 200000000000), (76572553533 / 125000000000), (28131786713 / 200000000000), (30854041049 / 500000000000)⟩, ⟨(21646932273 / 200000000000), (306354001957 / 500000000000), (35150561449 / 250000000000), (61713985357 / 1000000000000)⟩, ⟨(21646932273 / 200000000000), (612835656949 / 1000000000000), (14054549677 / 100000000000), (1928746967 / 31250000000)⟩] : Vector Candidate 3 ).get

theorem geometryChecked : BlockGeometry .a01 997 3 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 997 3 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 997 3 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_997_1000.Rows997
