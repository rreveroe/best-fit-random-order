import BFAbsolute.Cert.TailIntervals.a917_615_959.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_615_959.Rows951

open BFAbsolute.Cert.TailIntervals.a917_615_959 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 8 → Candidate :=
  ( #v[⟨(11627800203 / 200000000000), (433604112957 / 1000000000000), (5732824239 / 40000000000), (10097891881 / 200000000000)⟩, ⟨(11627800203 / 200000000000), (216753044579 / 500000000000), (17919221867 / 125000000000), (3155691589 / 62500000000)⟩, ⟨(11627800203 / 200000000000), (86681606027 / 200000000000), (71693470303 / 500000000000), (10098535347 / 200000000000)⟩, ⟨(11627800203 / 200000000000), (216654967931 / 500000000000), (143420102993 / 1000000000000), (25247146669 / 500000000000)⟩, ⟨(11627800203 / 200000000000), (54151475789 / 125000000000), (17931657763 / 125000000000), (12623978809 / 250000000000)⟩, ⟨(11627800203 / 200000000000), (433113641459 / 1000000000000), (17935802243 / 125000000000), (5049754243 / 100000000000)⟩, ⟨(11627800203 / 200000000000), (108253860319 / 250000000000), (143519570521 / 1000000000000), (50499174923 / 1000000000000)⟩, ⟨(58079254001 / 1000000000000), (432721465471 / 1000000000000), (897204499 / 6250000000), (6312587163 / 125000000000)⟩] : Vector Candidate 8 ).get

theorem geometryChecked : BlockGeometry .a917 951 8 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a917 951 8 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a917 951 8 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a917_615_959.Rows951
