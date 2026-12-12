import BFAbsolute.Cert.TailIntervals.a01_94_103.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_94_103.Rows094

open BFAbsolute.Cert.TailIntervals.a01_94_103 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 9 → Candidate :=
  ( #v[⟨(8562247409 / 250000000000), (38202883223 / 100000000000), (109467914613 / 1000000000000), (29503776149 / 500000000000)⟩, ⟨(8562247409 / 250000000000), (190987072359 / 500000000000), (27376554801 / 250000000000), (11802744929 / 200000000000)⟩, ⟨(8562247409 / 250000000000), (190959721411 / 500000000000), (109544512819 / 1000000000000), (29509948683 / 500000000000)⟩, ⟨(8562247409 / 250000000000), (381864726533 / 1000000000000), (109582795471 / 1000000000000), (59026070461 / 1000000000000)⟩, ⟨(8562247409 / 250000000000), (190904997923 / 500000000000), (109621067171 / 1000000000000), (59032243931 / 1000000000000)⟩, ⟨(8562247409 / 250000000000), (381755250753 / 1000000000000), (27414831983 / 250000000000), (29519208889 / 500000000000)⟩, ⟨(8562247409 / 250000000000), (76340098249 / 200000000000), (27424394441 / 250000000000), (29522296001 / 500000000000)⟩, ⟨(267476411 / 7812500000), (95398236433 / 250000000000), (2743395417 / 25000000000), (14764104151 / 250000000000)⟩, ⟨(267476411 / 7812500000), (381538164791 / 1000000000000), (27443511173 / 250000000000), (59062590949 / 1000000000000)⟩] : Vector Candidate 9 ).get

theorem geometryChecked : BlockGeometry .a01 94 9 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 94 9 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 94 9 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_94_103.Rows094
