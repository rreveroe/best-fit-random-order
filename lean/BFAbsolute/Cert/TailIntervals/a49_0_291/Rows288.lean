import BFAbsolute.Cert.TailIntervals.a49_0_291.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_0_291.Rows288

open BFAbsolute.Cert.TailIntervals.a49_0_291 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 3 → Candidate :=
  ( #v[⟨(1405700407 / 50000000000), (166798686071 / 500000000000), (118393186899 / 1000000000000), (56754309723 / 1000000000000)⟩, ⟨(1405700407 / 50000000000), (333545427931 / 1000000000000), (118429926611 / 1000000000000), (56759607849 / 1000000000000)⟩, ⟨(1405700407 / 50000000000), (66698693891 / 200000000000), (59233329039 / 500000000000), (56764906151 / 1000000000000)⟩] : Vector Candidate 3 ).get

theorem geometryChecked : BlockGeometry .a49 288 3 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a49 288 3 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a49 288 3 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a49_0_291.Rows288
