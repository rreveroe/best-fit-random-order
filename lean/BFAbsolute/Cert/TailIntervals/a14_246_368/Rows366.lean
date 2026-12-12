import BFAbsolute.Cert.TailIntervals.a14_246_368.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_246_368.Rows366

open BFAbsolute.Cert.TailIntervals.a14_246_368 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 2 → Candidate :=
  ( #v[⟨(18706769427 / 500000000000), (191978606271 / 500000000000), (120158458857 / 1000000000000), (29134844453 / 500000000000)⟩, ⟨(18706769427 / 500000000000), (191947773031 / 500000000000), (60097157197 / 500000000000), (11655174811 / 200000000000)⟩] : Vector Candidate 2 ).get

theorem geometryChecked : BlockGeometry .a14 366 2 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 366 2 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 366 2 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_246_368.Rows366
