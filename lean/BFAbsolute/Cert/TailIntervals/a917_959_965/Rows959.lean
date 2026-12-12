import BFAbsolute.Cert.TailIntervals.a917_959_965.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_959_965.Rows959

open BFAbsolute.Cert.TailIntervals.a917_959_965 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 6 → Candidate :=
  ( #v[⟨(50260332007 / 500000000000), (292532804641 / 500000000000), (143585865909 / 1000000000000), (60855791857 / 1000000000000)⟩, ⟨(50260332007 / 500000000000), (116986710463 / 200000000000), (71809504367 / 500000000000), (30420778361 / 500000000000)⟩, ⟨(50260332007 / 500000000000), (584801447097 / 1000000000000), (71826074161 / 500000000000), (30413665819 / 500000000000)⟩, ⟨(50260332007 / 500000000000), (584669293593 / 1000000000000), (71842642339 / 500000000000), (7601639577 / 125000000000)⟩, ⟨(50260332007 / 500000000000), (292268545883 / 500000000000), (143718417811 / 1000000000000), (60798911669 / 1000000000000)⟩, ⟨(50260332007 / 500000000000), (584404841579 / 1000000000000), (5750061909 / 40000000000), (60784716811 / 1000000000000)⟩] : Vector Candidate 6 ).get

theorem geometryChecked : BlockGeometry .a917 959 6 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a917 959 6 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a917 959 6 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a917_959_965.Rows959
