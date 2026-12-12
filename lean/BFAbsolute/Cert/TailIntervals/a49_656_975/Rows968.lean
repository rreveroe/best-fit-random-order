import BFAbsolute.Cert.TailIntervals.a49_656_975.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_656_975.Rows968

open BFAbsolute.Cert.TailIntervals.a49_656_975 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 7 → Candidate :=
  ( #v[⟨(63575651623 / 1000000000000), (114072352779 / 250000000000), (141794369673 / 1000000000000), (54388582491 / 1000000000000)⟩, ⟨(63575651623 / 1000000000000), (91237613567 / 200000000000), (70913407251 / 500000000000), (271961453 / 5000000000)⟩, ⟨(63575651623 / 1000000000000), (228043344291 / 500000000000), (1418592553 / 10000000000), (54396004703 / 1000000000000)⟩, ⟨(63575651623 / 1000000000000), (455985273329 / 1000000000000), (70945846037 / 500000000000), (27199862401 / 500000000000)⟩, ⟨(31769225073 / 500000000000), (455784035881 / 1000000000000), (141924124829 / 1000000000000), (5440757057 / 100000000000)⟩, ⟨(31769225073 / 500000000000), (227841285091 / 500000000000), (141956553571 / 1000000000000), (27205654731 / 500000000000)⟩, ⟨(31769225073 / 500000000000), (455581068411 / 1000000000000), (28397795661 / 200000000000), (6801881793 / 125000000000)⟩] : Vector Candidate 7 ).get

theorem geometryChecked : BlockGeometry .a49 968 7 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a49 968 7 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a49 968 7 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a49_656_975.Rows968
