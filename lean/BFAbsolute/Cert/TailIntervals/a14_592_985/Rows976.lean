import BFAbsolute.Cert.TailIntervals.a14_592_985.Upper
import BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a14_592_985.Rows976

open BFAbsolute.Cert.TailIntervals.a14_592_985 BFAbsolute.Cert.TailIntervalBlocks

def candidates : Fin 9 → Candidate :=
  ( #v[⟨(11547861009 / 200000000000), (434145559131 / 1000000000000), (70380919579 / 500000000000), (57810832383 / 1000000000000)⟩, ⟨(11547861009 / 200000000000), (434050187403 / 1000000000000), (140793842009 / 1000000000000), (5781720121 / 100000000000)⟩, ⟨(11547861009 / 200000000000), (216977391107 / 500000000000), (28165168069 / 200000000000), (14455893583 / 250000000000)⟩, ⟨(11547861009 / 200000000000), (216929671769 / 500000000000), (35214458543 / 250000000000), (14457487937 / 250000000000)⟩, ⟨(11547861009 / 200000000000), (433763871353 / 1000000000000), (70444911747 / 500000000000), (2891816673 / 50000000000)⟩, ⟨(11547861009 / 200000000000), (6776068213 / 15625000000), (140921808317 / 1000000000000), (57842719467 / 1000000000000)⟩, ⟨(28851643289 / 500000000000), (433468968041 / 1000000000000), (70476894323 / 500000000000), (11571418251 / 200000000000)⟩, ⟨(28851643289 / 500000000000), (433373417531 / 1000000000000), (35246441121 / 250000000000), (57863488687 / 1000000000000)⟩, ⟨(28851643289 / 500000000000), (433277833421 / 1000000000000), (70508867919 / 500000000000), (7233736301 / 125000000000)⟩] : Vector Candidate 9 ).get

theorem geometryChecked : BlockGeometry .a14 976 9 (by decide) candidates := by
  decide +kernel

#check geometryChecked

theorem windowsChecked : BlockWindows .a14 976 9 (by decide) candidates initialMass := by
  decide +kernel

#check windowsChecked

theorem rows : BlockRows .a14 976 9 :=
  rows_r3_of_interval_block (by decide) upperTable (by decide) (by decide) initial_eq
    geometryChecked windowsChecked

#check rows

end BFAbsolute.Cert.TailIntervals.a14_592_985.Rows976
