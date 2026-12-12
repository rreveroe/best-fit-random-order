import BFAbsolute.Cert.TailIntervals.a01_84_94.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_84_94.Rows084

open BFAbsolute.Cert.TailIntervals.a01_84_94 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 10 → Candidate :=
  ( #v[⟨(852153999 / 25000000000), (381590270919 / 1000000000000), (109084262431 / 1000000000000), (59007858109 / 1000000000000)⟩, ⟨(852153999 / 25000000000), (190767932537 / 500000000000), (109122677433 / 1000000000000), (59014022373 / 1000000000000)⟩, ⟨(852153999 / 25000000000), (76296288991 / 200000000000), (109161081341 / 1000000000000), (5902018699 / 100000000000)⟩, ⟨(34074323627 / 1000000000000), (190687399759 / 500000000000), (21839894833 / 200000000000), (7378994439 / 125000000000)⟩, ⟨(34074323627 / 1000000000000), (190660179063 / 500000000000), (54618927959 / 500000000000), (59038120201 / 1000000000000)⟩, ⟨(34074323627 / 1000000000000), (9531647561 / 25000000000), (109276226611 / 1000000000000), (11808857049 / 200000000000)⟩, ⟨(34074323627 / 1000000000000), (381211432453 / 1000000000000), (54657293129 / 500000000000), (14762612661 / 250000000000)⟩, ⟨(34074323627 / 1000000000000), (381156948157 / 1000000000000), (10935293487 / 100000000000), (147641541 / 2500000000)⟩, ⟨(34074323627 / 1000000000000), (190551224773 / 500000000000), (54695636229 / 500000000000), (29531391257 / 500000000000)⟩, ⟨(34074323627 / 1000000000000), (95261984153 / 250000000000), (21885919807 / 200000000000), (59068948987 / 1000000000000)⟩] : Vector Candidate 10 ).get

theorem geometryChecked : BlockGeometry .a01 84 10 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 84 10 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 84 10 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_84_94.Rows084
