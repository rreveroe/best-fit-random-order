import BFAbsolute.Cert.TailIntervals.a01_991_997.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_991_997.Rows991

open BFAbsolute.Cert.TailIntervals.a01_991_997 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 6 → Candidate :=
  ( #v[⟨(21455313069 / 200000000000), (305121249679 / 500000000000), (140468867743 / 1000000000000), (61501318989 / 1000000000000)⟩, ⟨(21455313069 / 200000000000), (305054794269 / 500000000000), (140500557267 / 1000000000000), (240207779 / 3906250000)⟩, ⟨(21455313069 / 200000000000), (609976630443 / 1000000000000), (140532242031 / 1000000000000), (6148507831 / 100000000000)⟩, ⟨(26810232511 / 250000000000), (609787157239 / 1000000000000), (70281961019 / 500000000000), (61472517259 / 1000000000000)⟩, ⟨(26810232511 / 250000000000), (12193082323 / 20000000000), (140595597293 / 1000000000000), (6146444797 / 100000000000)⟩, ⟨(26810232511 / 250000000000), (121904205537 / 200000000000), (140627267801 / 1000000000000), (15364098291 / 250000000000)⟩] : Vector Candidate 6 ).get

theorem geometryChecked : BlockGeometry .a01 991 6 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 991 6 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 991 6 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_991_997.Rows991
