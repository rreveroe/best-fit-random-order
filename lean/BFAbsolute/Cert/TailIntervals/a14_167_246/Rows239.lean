import BFAbsolute.Cert.TailIntervals.a14_167_246.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_167_246.Rows239

open BFAbsolute.Cert.TailIntervals.a14_167_246 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 7 → Candidate :=
  ( #v[⟨(10871589 / 312500000), (376641413757 / 1000000000000), (115536451497 / 1000000000000), (58357034847 / 1000000000000)⟩, ⟨(10871589 / 312500000), (376584127847 / 1000000000000), (115573398493 / 1000000000000), (29181549243 / 500000000000)⟩, ⟨(10871589 / 312500000), (376526826323 / 1000000000000), (115610336327 / 1000000000000), (29184581339 / 500000000000)⟩, ⟨(10871589 / 312500000), (188234754589 / 500000000000), (115647265007 / 1000000000000), (1824225857 / 31250000000)⟩, ⟨(10871589 / 312500000), (188206088201 / 500000000000), (115684184543 / 1000000000000), (58381292723 / 1000000000000)⟩, ⟨(6954942873 / 200000000000), (94073131017 / 250000000000), (23144218989 / 200000000000), (58393539753 / 1000000000000)⟩, ⟨(6954942873 / 200000000000), (75247033861 / 200000000000), (115757996221 / 1000000000000), (29199802751 / 500000000000)⟩] : Vector Candidate 7 ).get

theorem geometryChecked : BlockGeometry .a14 239 7 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 239 7 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 239 7 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_167_246.Rows239
