import BFAbsolute.Cert.TailIntervals.a01_0_51.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_0_51.Rows048

open BFAbsolute.Cert.TailIntervals.a01_0_51 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 3 → Candidate :=
  ( #v[⟨(8306449877 / 250000000000), (378375056893 / 1000000000000), (53846914643 / 500000000000), (59126277269 / 1000000000000)⟩, ⟨(8306449877 / 250000000000), (94580468641 / 250000000000), (107732651937 / 1000000000000), (29566200987 / 500000000000)⟩, ⟨(8306449877 / 250000000000), (378268678411 / 1000000000000), (26942865761 / 250000000000), (2956926347 / 50000000000)⟩] : Vector Candidate 3 ).get

theorem geometryChecked : BlockGeometry .a01 48 3 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 48 3 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 48 3 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_0_51.Rows048
