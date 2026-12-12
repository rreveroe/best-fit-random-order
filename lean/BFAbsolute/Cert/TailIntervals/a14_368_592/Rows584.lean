import BFAbsolute.Cert.TailIntervals.a14_368_592.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_368_592.Rows584

open BFAbsolute.Cert.TailIntervals.a14_368_592 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 8 → Candidate :=
  ( #v[⟨(10765234141 / 250000000000), (99822711269 / 250000000000), (7987348087 / 62500000000), (58053036759 / 1000000000000)⟩, ⟨(10765234141 / 250000000000), (99805008563 / 250000000000), (127831846933 / 1000000000000), (58059405731 / 1000000000000)⟩, ⟨(21519919591 / 500000000000), (399072320889 / 1000000000000), (12786611799 / 100000000000), (58072851877 / 1000000000000)⟩, ⟨(21519919591 / 500000000000), (12468796271 / 31250000000), (12790038257 / 100000000000), (29039612061 / 500000000000)⟩, ⟨(21519919591 / 500000000000), (398930619077 / 1000000000000), (127934640679 / 1000000000000), (29042798991 / 500000000000)⟩, ⟨(21519919591 / 500000000000), (398859736091 / 1000000000000), (31992223081 / 250000000000), (29045986729 / 500000000000)⟩, ⟨(21519919591 / 500000000000), (398788831701 / 1000000000000), (128003137511 / 1000000000000), (58098350551 / 1000000000000)⟩, ⟨(21519919591 / 500000000000), (199358952947 / 500000000000), (128037376247 / 1000000000000), (29052364631 / 500000000000)⟩] : Vector Candidate 8 ).get

theorem geometryChecked : BlockGeometry .a14 584 8 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 584 8 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 584 8 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_368_592.Rows584
