import BFAbsolute.Cert.TailIntervals.a01_174_199.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_174_199.Rows198

open BFAbsolute.Cert.TailIntervals.a01_174_199 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 1 → Candidate :=
  ( #v[⟨(7226614241 / 200000000000), (38721599923 / 100000000000), (113394886773 / 1000000000000), (58958926117 / 1000000000000)⟩] : Vector Candidate 1 ).get

theorem geometryChecked : BlockGeometry .a01 198 1 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 198 1 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 198 1 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_174_199.Rows198
