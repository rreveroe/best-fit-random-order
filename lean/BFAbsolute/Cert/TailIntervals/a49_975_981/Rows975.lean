import BFAbsolute.Cert.TailIntervals.a49_975_981.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a49_975_981.Rows975

open BFAbsolute.Cert.TailIntervals.a49_975_981 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 6 → Candidate :=
  ( #v[⟨(4156269741 / 40000000000), (298869199487 / 500000000000), (142021399037 / 1000000000000), (60790926037 / 1000000000000)⟩, ⟨(4156269741 / 40000000000), (597605886841 / 1000000000000), (142053815771 / 1000000000000), (60780160989 / 1000000000000)⟩, ⟨(4156269741 / 40000000000), (597473326941 / 1000000000000), (28417245703 / 200000000000), (60769408649 / 1000000000000)⟩, ⟨(4156269741 / 40000000000), (14933517981 / 25000000000), (142118637273 / 1000000000000), (60758669031 / 1000000000000)⟩, ⟨(51924811571 / 500000000000), (119416327669 / 200000000000), (2843020841 / 20000000000), (30367274853 / 500000000000)⟩, ⟨(51924811571 / 500000000000), (596948961971 / 1000000000000), (142183442853 / 1000000000000), (60723860187 / 1000000000000)⟩] : Vector Candidate 6 ).get

theorem geometryChecked : BlockGeometry .a49 975 6 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a49 975 6 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a49 975 6 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a49_975_981.Rows975
