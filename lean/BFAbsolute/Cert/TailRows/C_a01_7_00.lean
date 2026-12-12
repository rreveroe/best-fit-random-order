import BFAbsolute.Cert.TableCoverage
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic


private def C_a01_7_00_row0_candidate : Candidate := ⟨50420341/1000000000, 6486402063/15625000000, 8072529841/1000000000000, 50893461953/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row0 : RowOK .a01 0 .r7 C_a01_7_00_row0_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row1_candidate : Candidate := ⟨50386251/1000000000, 165988427/400000000, 8678466307/1000000000000, 25469952887/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row1 : RowOK .a01 1 .r7 C_a01_7_00_row1_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row2_candidate : Candidate := ⟨10070491/200000000, 207406814743/500000000000, 9244964043/1000000000000, 50984047427/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row2 : RowOK .a01 2 .r7 C_a01_7_00_row2_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row3_candidate : Candidate := ⟨10063791/200000000, 207328713823/500000000000, 4889439833/500000000000, 51026268519/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row3 : RowOK .a01 3 .r7 C_a01_7_00_row3_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row4_candidate : Candidate := ⟨50285749/1000000000, 207251227163/500000000000, 10285288567/1000000000000, 25533426423/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row4 : RowOK .a01 4 .r7 C_a01_7_00_row4_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row5_candidate : Candidate := ⟨12563209/250000000, 414348706187/1000000000000, 1346009041/125000000000, 12776504349/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row5 : RowOK .a01 5 .r7 C_a01_7_00_row5_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row6_candidate : Candidate := ⟨6277527/125000000, 103549046051/250000000000, 5615139159/500000000000, 51143932357/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row6 : RowOK .a01 6 .r7 C_a01_7_00_row6_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row7_candidate : Candidate := ⟨10035559/200000000, 51752319919/125000000000, 1167435097/100000000000, 2559252147/50000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row7 : RowOK .a01 7 .r7 C_a01_7_00_row7_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row8_candidate : Candidate := ⟨50145757/1000000000, 103467114403/250000000000, 12102286621/1000000000000, 51220843743/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row8 : RowOK .a01 8 .r7 C_a01_7_00_row8_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row9_candidate : Candidate := ⟨6264251/125000000, 206859783859/500000000000, 3128935173/250000000000, 25627868573/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row9 : RowOK .a01 9 .r7 C_a01_7_00_row9_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row10_candidate : Candidate := ⟨50082549/1000000000, 206785947469/500000000000, 12916104009/1000000000000, 5128980063/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row10 : RowOK .a01 10 .r7 C_a01_7_00_row10_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row11_candidate : Candidate := ⟨50051377/1000000000, 51678178399/125000000000, 13304558463/1000000000000, 51323101333/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row11 : RowOK .a01 11 .r7 C_a01_7_00_row11_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row12_candidate : Candidate := ⟨50020493/1000000000, 1614375663/3906250000, 13682118469/1000000000000, 51355695721/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row12 : RowOK .a01 12 .r7 C_a01_7_00_row12_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row13_candidate : Candidate := ⟨9997979/200000000, 51642014347/125000000000, 14049662409/1000000000000, 51387633651/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row13 : RowOK .a01 13 .r7 C_a01_7_00_row13_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row14_candidate : Candidate := ⟨49949421/1000000000, 412966590799/1000000000000, 23052731/1600000000, 6427911039/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row14 : RowOK .a01 14 .r7 C_a01_7_00_row14_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row15_candidate : Candidate := ⟨24959697/500000000, 412824922499/1000000000000, 461177363/31250000000, 51454036713/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row15 : RowOK .a01 15 .r7 C_a01_7_00_row15_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row16_candidate : Candidate := ⟨997793/20000000, 412684446487/1000000000000, 94371341/6250000000, 12871060951/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row16 : RowOK .a01 16 .r7 C_a01_7_00_row16_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row17_candidate : Candidate := ⟨4986019/100000000, 12892036499/31250000000, 15433703833/1000000000000, 25756969489/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row17 : RowOK .a01 17 .r7 C_a01_7_00_row17_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row18_candidate : Candidate := ⟨12457753/250000000, 103101769777/250000000000, 3152203501/200000000000, 51543149479/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row18 : RowOK .a01 18 .r7 C_a01_7_00_row18_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_7_00_row19_candidate : Candidate := ⟨12450529/250000000, 1649080723/4000000000, 16081781549/1000000000000, 51571899199/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_7_00_row19 : RowOK .a01 19 .r7 C_a01_7_00_row19_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

theorem C_a01_7_00 : ChunkOK .a01 .r7 0 20 := by
  intro j hj
  fin_cases j
  · exact ⟨_, C_a01_7_00_row0⟩
  · exact ⟨_, C_a01_7_00_row1⟩
  · exact ⟨_, C_a01_7_00_row2⟩
  · exact ⟨_, C_a01_7_00_row3⟩
  · exact ⟨_, C_a01_7_00_row4⟩
  · exact ⟨_, C_a01_7_00_row5⟩
  · exact ⟨_, C_a01_7_00_row6⟩
  · exact ⟨_, C_a01_7_00_row7⟩
  · exact ⟨_, C_a01_7_00_row8⟩
  · exact ⟨_, C_a01_7_00_row9⟩
  · exact ⟨_, C_a01_7_00_row10⟩
  · exact ⟨_, C_a01_7_00_row11⟩
  · exact ⟨_, C_a01_7_00_row12⟩
  · exact ⟨_, C_a01_7_00_row13⟩
  · exact ⟨_, C_a01_7_00_row14⟩
  · exact ⟨_, C_a01_7_00_row15⟩
  · exact ⟨_, C_a01_7_00_row16⟩
  · exact ⟨_, C_a01_7_00_row17⟩
  · exact ⟨_, C_a01_7_00_row18⟩
  · exact ⟨_, C_a01_7_00_row19⟩

#check C_a01_7_00
#print axioms C_a01_7_00

end BFAbsolute.Cert.TailRows
