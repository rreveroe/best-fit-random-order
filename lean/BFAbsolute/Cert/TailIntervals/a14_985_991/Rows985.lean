import BFAbsolute.Cert.TailIntervals.a14_985_991.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_985_991.Rows985

open BFAbsolute.Cert.TailIntervals.a14_985_991 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 6 → Candidate :=
  ( #v[⟨(26503586481 / 250000000000), (37848671757 / 62500000000), (17631212839 / 125000000000), (61169232173 / 1000000000000)⟩, ⟨(26503586481 / 250000000000), (151361494789 / 250000000000), (14108166511 / 100000000000), (61160648193 / 1000000000000)⟩, ⟨(26503586481 / 250000000000), (30265658137 / 50000000000), (70556811519 / 500000000000), (61152078279 / 1000000000000)⟩, ⟨(26503586481 / 250000000000), (151295074707 / 250000000000), (141145576501 / 1000000000000), (61143522441 / 1000000000000)⟩, ⟨(26494484693 / 250000000000), (120997684493 / 200000000000), (141177525503 / 1000000000000), (61129954599 / 1000000000000)⟩, ⟨(26494484693 / 250000000000), (604855475741 / 1000000000000), (141209470049 / 1000000000000), (61121442183 / 1000000000000)⟩] : Vector Candidate 6 ).get

theorem geometryChecked : BlockGeometry .a14 985 6 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 985 6 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 985 6 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_985_991.Rows985
