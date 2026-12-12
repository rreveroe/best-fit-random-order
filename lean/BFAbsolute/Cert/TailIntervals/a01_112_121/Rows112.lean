import BFAbsolute.Cert.TailIntervals.a01_112_121.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_112_121.Rows112

open BFAbsolute.Cert.TailIntervals.a01_112_121 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 9 → Candidate :=
  ( #v[⟨(34602287357 / 1000000000000), (76624903101 / 200000000000), (3442366489 / 31250000000), (1843234441 / 31250000000)⟩, ⟨(34602287357 / 1000000000000), (19153463619 / 50000000000), (27548459121 / 250000000000), (58989691181 / 1000000000000)⟩, ⟨(2161881391 / 62500000000), (11967527637 / 31250000000), (27557983639 / 250000000000), (29500776989 / 500000000000)⟩, ⟨(2161881391 / 62500000000), (382905619559 / 1000000000000), (35286407 / 320000000), (59007743263 / 1000000000000)⟩, ⟨(2161881391 / 62500000000), (95712585031 / 250000000000), (27577024613 / 250000000000), (29506966483 / 500000000000)⟩, ⟨(2161881391 / 62500000000), (382795046071 / 1000000000000), (1103461643 / 10000000000), (11804024617 / 200000000000)⟩, ⟨(2161881391 / 62500000000), (23921233587 / 62500000000), (110384219429 / 1000000000000), (29513156811 / 500000000000)⟩, ⟨(2161881391 / 62500000000), (382684414079 / 1000000000000), (110422263851 / 1000000000000), (59032504579 / 1000000000000)⟩, ⟨(2161881391 / 62500000000), (3061032609 / 8000000000), (55230148789 / 500000000000), (11807739191 / 200000000000)⟩] : Vector Candidate 9 ).get

theorem geometryChecked : BlockGeometry .a01 112 9 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a01 112 9 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a01 112 9 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a01_112_121.Rows112
