import BFAbsolute.Cert.TailIntervals.a01_296_399.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_296_399.Rows392

open BFAbsolute.Cert.TailIntervals.a01_296_399 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 7 → Candidate :=
  ( #v[⟨(20311966037 / 500000000000), (80025383117 / 200000000000), (120443403159 / 1000000000000), (58724964941 / 1000000000000)⟩, ⟨(20311966037 / 500000000000), (12501936817 / 31250000000), (1204788911 / 10000000000), (5873139729 / 100000000000)⟩, ⟨(20311966037 / 500000000000), (12499906943 / 31250000000), (120514370917 / 1000000000000), (58737830817 / 1000000000000)⟩, ⟨(20311966037 / 500000000000), (399932047671 / 1000000000000), (15068730327 / 125000000000), (58744265521 / 1000000000000)⟩, ⟨(20303854921 / 500000000000), (399805317189 / 1000000000000), (24117061241 / 200000000000), (58757003021 / 1000000000000)⟩, ⟨(20303854921 / 500000000000), (399740315389 / 1000000000000), (120620761693 / 1000000000000), (7345429981 / 125000000000)⟩, ⟨(20303854921 / 500000000000), (399675295023 / 1000000000000), (60328104543 / 500000000000), (58769877853 / 1000000000000)⟩] : Vector Candidate 7 ).get

theorem geometryChecked : BlockGeometry .a01 392 7 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 392 7 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 392 7 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_296_399.Rows392
