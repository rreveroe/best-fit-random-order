import BFAbsolute.Cert.TailIntervals.a01_399_597.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_399_597.Rows591

open BFAbsolute.Cert.TailIntervals.a01_399_597 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 6 → Candidate :=
  ( #v[⟨(11452675451 / 250000000000), (412927531873 / 1000000000000), (127354819507 / 1000000000000), (58619960959 / 1000000000000)⟩, ⟨(11452675451 / 250000000000), (2580338237 / 6250000000), (31847207691 / 250000000000), (58626534143 / 1000000000000)⟩, ⟨(11452675451 / 250000000000), (103195170429 / 250000000000), (127422835259 / 1000000000000), (29316554629 / 500000000000)⟩, ⟨(11452675451 / 250000000000), (25794201453 / 62500000000), (127456832997 / 1000000000000), (11727937261 / 200000000000)⟩, ⟨(11452675451 / 250000000000), (412633742501 / 1000000000000), (63745411993 / 500000000000), (58646265283 / 1000000000000)⟩, ⟨(11452675451 / 250000000000), (412560239461 / 1000000000000), (127524808231 / 1000000000000), (11730569239 / 200000000000)⟩] : Vector Candidate 6 ).get

theorem geometryChecked : BlockGeometry .a01 591 6 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 591 6 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 591 6 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_399_597.Rows591
