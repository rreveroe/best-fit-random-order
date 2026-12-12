import BFAbsolute.Cert.TailIntervals.a49_291_656.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_291_656.Rows651

open BFAbsolute.Cert.TailIntervals.a49_291_656 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 5 → Candidate :=
  ( #v[⟨(36163211453 / 1000000000000), (179481840921 / 500000000000), (65626595471 / 500000000000), (3520517841 / 62500000000)⟩, ⟨(36163211453 / 1000000000000), (358897792189 / 1000000000000), (65643732423 / 500000000000), (56334024357 / 1000000000000)⟩, ⟨(36163211453 / 1000000000000), (358831882353 / 1000000000000), (32830433317 / 250000000000), (2816988213 / 50000000000)⟩, ⟨(36163211453 / 1000000000000), (358765952321 / 1000000000000), (26271199243 / 200000000000), (56345505163 / 1000000000000)⟩, ⟨(36163211453 / 1000000000000), (2241875013 / 6250000000), (65695126847 / 500000000000), (56351247069 / 1000000000000)⟩] : Vector Candidate 5 ).get

theorem geometryChecked : BlockGeometry .a49 651 5 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a49 651 5 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a49 651 5 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a49_291_656.Rows651
