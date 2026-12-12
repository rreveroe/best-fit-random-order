import BFAbsolute.Cert.TableCoverage
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic


private def C_a01_4_00_row0_candidate : Candidate := ⟨50420341/1000000000, 6486402063/15625000000, 8072529841/1000000000000, 50893461953/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row0 : RowOK .a01 0 .r4 C_a01_4_00_row0_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row1_candidate : Candidate := ⟨1260743/25000000, 415100287277/1000000000000, 4660682611/500000000000, 50965923073/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row1 : RowOK .a01 1 .r4 C_a01_4_00_row1_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row2_candidate : Candidate := ⟨25219587/500000000, 6485486529/15625000000, 416864603/40000000000, 51030139207/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row2 : RowOK .a01 2 .r4 C_a01_4_00_row2_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row3_candidate : Candidate := ⟨50448701/1000000000, 415042274881/1000000000000, 11416320407/1000000000000, 51088490741/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row3 : RowOK .a01 3 .r4 C_a01_4_00_row3_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row4_candidate : Candidate := ⟨50458303/1000000000, 51876713343/125000000000, 12331049523/1000000000000, 25571195469/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row4 : RowOK .a01 4 .r4 C_a01_4_00_row4_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row5_candidate : Candidate := ⟨2523399/50000000, 103746358299/250000000000, 6591230783/500000000000, 51192761219/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row5 : RowOK .a01 5 .r4 C_a01_4_00_row5_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row6_candidate : Candidate := ⟨50477731/1000000000, 41495744967/100000000000, 2796425601/200000000000, 12810060513/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row6 : RowOK .a01 6 .r4 C_a01_4_00_row6_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row7_candidate : Candidate := ⟨10095493/200000000, 103725908663/250000000000, 7369236973/500000000000, 12822390109/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row7 : RowOK .a01 7 .r4 C_a01_4_00_row7_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row8_candidate : Candidate := ⟨25243683/500000000, 414876248933/1000000000000, 15457859657/1000000000000, 25666269807/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row8 : RowOK .a01 8 .r4 C_a01_4_00_row8_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row9_candidate : Candidate := ⟨25248671/500000000, 414849156837/1000000000000, 4036306607/250000000000, 2054948839/40000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row9 : RowOK .a01 9 .r4 C_a01_4_00_row9_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row10_candidate : Candidate := ⟨50507393/1000000000, 41482235811/100000000000, 8402251901/500000000000, 25706661027/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row10 : RowOK .a01 10 .r4 C_a01_4_00_row10_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row11_candidate : Candidate := ⟨631469/12500000, 41479585681/100000000000, 17438877837/1000000000000, 51451518943/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row11 : RowOK .a01 11 .r4 C_a01_4_00_row11_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row12_candidate : Candidate := ⟨50527721/1000000000, 414769644059/1000000000000, 9025487147/500000000000, 51488457711/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row12 : RowOK .a01 12 .r4 C_a01_4_00_row12_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row13_candidate : Candidate := ⟨50537999/1000000000, 103685933133/250000000000, 9321493797/500000000000, 12881064739/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row13 : RowOK .a01 13 .r4 C_a01_4_00_row13_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row14_candidate : Candidate := ⟨50538189/1000000000, 41469182531/100000000000, 9608386971/500000000000, 12890818647/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row14 : RowOK .a01 14 .r4 C_a01_4_00_row14_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row15_candidate : Candidate := ⟨25274309/500000000, 414666512759/1000000000000, 617935003/31250000000, 12899272561/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row15 : RowOK .a01 15 .r4 C_a01_4_00_row15_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row16_candidate : Candidate := ⟨50559123/1000000000, 414641496383/1000000000000, 1015789757/50000000000, 25815017763/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row16 : RowOK .a01 16 .r4 C_a01_4_00_row16_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row17_candidate : Candidate := ⟨50569703/1000000000, 414616771617/1000000000000, 2084359013/100000000000, 10332435359/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row17 : RowOK .a01 17 .r4 C_a01_4_00_row17_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row18_candidate : Candidate := ⟨1264509/25000000, 103648086703/250000000000, 5339587227/250000000000, 6461696413/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row18 : RowOK .a01 18 .r4 C_a01_4_00_row18_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_4_00_row19_candidate : Candidate := ⟨50591093/1000000000, 207284108699/500000000000, 21860992383/1000000000000, 51724270463/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_4_00_row19 : RowOK .a01 19 .r4 C_a01_4_00_row19_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

theorem C_a01_4_00 : ChunkOK .a01 .r4 0 20 := by
  intro j hj
  fin_cases j
  · exact ⟨_, C_a01_4_00_row0⟩
  · exact ⟨_, C_a01_4_00_row1⟩
  · exact ⟨_, C_a01_4_00_row2⟩
  · exact ⟨_, C_a01_4_00_row3⟩
  · exact ⟨_, C_a01_4_00_row4⟩
  · exact ⟨_, C_a01_4_00_row5⟩
  · exact ⟨_, C_a01_4_00_row6⟩
  · exact ⟨_, C_a01_4_00_row7⟩
  · exact ⟨_, C_a01_4_00_row8⟩
  · exact ⟨_, C_a01_4_00_row9⟩
  · exact ⟨_, C_a01_4_00_row10⟩
  · exact ⟨_, C_a01_4_00_row11⟩
  · exact ⟨_, C_a01_4_00_row12⟩
  · exact ⟨_, C_a01_4_00_row13⟩
  · exact ⟨_, C_a01_4_00_row14⟩
  · exact ⟨_, C_a01_4_00_row15⟩
  · exact ⟨_, C_a01_4_00_row16⟩
  · exact ⟨_, C_a01_4_00_row17⟩
  · exact ⟨_, C_a01_4_00_row18⟩
  · exact ⟨_, C_a01_4_00_row19⟩

#check C_a01_4_00
#print axioms C_a01_4_00

end BFAbsolute.Cert.TailRows
