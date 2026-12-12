import BFAbsolute.Cert.TailIntervals.a14_0_102.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_0_102.Rows096

open BFAbsolute.Cert.TailIntervals.a14_0_102 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 6 → Candidate :=
  ( #v[⟨(15965075349 / 500000000000), (11483760743 / 31250000000), (110153679477 / 1000000000000), (14638732003 / 250000000000)⟩, ⟨(15965075349 / 500000000000), (183713817383 / 500000000000), (55096021137 / 500000000000), (29280423101 / 500000000000)⟩, ⟨(15965075349 / 500000000000), (367374911923 / 1000000000000), (110230394389 / 1000000000000), (58566764629 / 1000000000000)⟩, ⟨(15965075349 / 500000000000), (367322175239 / 1000000000000), (22053747167 / 200000000000), (14643170823 / 250000000000)⟩, ⟨(15965075349 / 500000000000), (91817356177 / 250000000000), (110307066623 / 1000000000000), (58578602193 / 1000000000000)⟩, ⟨(15965075349 / 500000000000), (367216660321 / 1000000000000), (22069077353 / 200000000000), (58584521331 / 1000000000000)⟩] : Vector Candidate 6 ).get

theorem geometryChecked : BlockGeometry .a14 96 6 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 96 6 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 96 6 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_0_102.Rows096
