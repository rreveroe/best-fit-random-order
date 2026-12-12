import BFAbsolute.Cert.TailIntervals.a01_103_112.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_103_112.Rows103

open BFAbsolute.Cert.TailIntervals.a01_103_112 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 9 → Candidate :=
  ( #v[⟨(34416472419 / 1000000000000), (382526446679 / 1000000000000), (109812261811 / 1000000000000), (29499406183 / 500000000000)⟩, ⟨(34416472419 / 1000000000000), (47808936173 / 125000000000), (109850468049 / 1000000000000), (59004992831 / 1000000000000)⟩, ⟨(34416472419 / 1000000000000), (382416517599 / 1000000000000), (109888663419 / 1000000000000), (59011173689 / 1000000000000)⟩, ⟨(34416472419 / 1000000000000), (382361531319 / 1000000000000), (10992684793 / 100000000000), (29508677471 / 500000000000)⟩, ⟨(34416472419 / 1000000000000), (76461306107 / 200000000000), (27491255399 / 250000000000), (59023536591 / 1000000000000)⟩, ⟨(17202187891 / 500000000000), (9554963969 / 25000000000), (27500796107 / 250000000000), (59035381119 / 1000000000000)⟩, ⟨(17202187891 / 500000000000), (38214353641 / 100000000000), (55020668219 / 500000000000), (11808312587 / 200000000000)⟩, ⟨(17202187891 / 500000000000), (23880531221 / 62500000000), (110079477637 / 1000000000000), (14761936287 / 250000000000)⟩, ⟨(17202187891 / 500000000000), (38203344813 / 100000000000), (27529402009 / 250000000000), (59053927759 / 1000000000000)⟩] : Vector Candidate 9 ).get

theorem geometryChecked : BlockGeometry .a01 103 9 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 103 9 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 103 9 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_103_112.Rows103
