import BFAbsolute.Cert.TailIntervals.a14_991_1000.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_991_1000.Rows991

open BFAbsolute.Cert.TailIntervals.a14_991_1000 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 9 → Candidate :=
  ( #v[⟨(53482888117 / 500000000000), (75988312941 / 125000000000), (4413794067 / 31250000000), (61382144159 / 1000000000000)⟩, ⟨(53482888117 / 500000000000), (304016707417 / 500000000000), (70592484543 / 500000000000), (61388415789 / 1000000000000)⟩, ⟨(53482888117 / 500000000000), (24326416133 / 40000000000), (28225693407 / 200000000000), (12278940349 / 200000000000)⟩, ⟨(53482888117 / 500000000000), (15207186727 / 25000000000), (141071903891 / 1000000000000), (61401002051 / 1000000000000)⟩, ⟨(53482888117 / 500000000000), (24336584487 / 40000000000), (2203363743 / 15625000000), (61407316729 / 1000000000000)⟩, ⟨(53482888117 / 500000000000), (608541832687 / 1000000000000), (70479296959 / 500000000000), (307068229 / 5000000000)⟩, ⟨(53482888117 / 500000000000), (121733826139 / 200000000000), (70450923443 / 500000000000), (61419989287 / 1000000000000)⟩, ⟨(53482888117 / 500000000000), (608796506277 / 1000000000000), (70422519177 / 500000000000), (30713173607 / 500000000000)⟩, ⟨(53482888117 / 500000000000), (60892395951 / 100000000000), (70394084111 / 500000000000), (30716359801 / 500000000000)⟩] : Vector Candidate 9 ).get

theorem geometryChecked : BlockGeometry .a14 991 9 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 991 9 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 991 9 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_991_1000.Rows991
