import BFAbsolute.Cert.TableCoverage
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic


private def C_a01_1_00_row0_candidate : Candidate := ⟨2119037/62500000, 76967278021/200000000000, 105816509459/1000000000000, 7319019999/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row0 : RowOK .a01 0 .r1 C_a01_1_00_row0_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row1_candidate : Candidate := ⟨16979309/500000000, 48129245941/125000000000, 10591013573/100000000000, 58544471657/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row1 : RowOK .a01 1 .r1 C_a01_1_00_row1_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row2_candidate : Candidate := ⟨34012673/1000000000, 385231316993/1000000000000, 106003651487/1000000000000, 58536810879/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row2 : RowOK .a01 2 .r1 C_a01_1_00_row2_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row3_candidate : Candidate := ⟨8516689/250000000, 192714216441/500000000000, 4243882281/40000000000, 58529178023/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row3 : RowOK .a01 3 .r1 C_a01_1_00_row3_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row4_candidate : Candidate := ⟨8530217/250000000, 192812660699/500000000000, 53095176319/500000000000, 58521572661/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row4 : RowOK .a01 4 .r1 C_a01_1_00_row4_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row5_candidate : Candidate := ⟨34175009/1000000000, 385821982827/1000000000000, 106283538619/1000000000000, 58513994763/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row5 : RowOK .a01 5 .r1 C_a01_1_00_row5_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row6_candidate : Candidate := ⟨17114589/500000000, 77203682313/200000000000, 5318830763/50000000000, 58506444693/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row6 : RowOK .a01 6 .r1 C_a01_1_00_row6_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row7_candidate : Candidate := ⟨34272509/1000000000, 386166924407/1000000000000, 106469582851/1000000000000, 58504112613/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row7 : RowOK .a01 7 .r1 C_a01_1_00_row7_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row8_candidate : Candidate := ⟨2145421/62500000, 386362973873/1000000000000, 53281220841/500000000000, 29248304759/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row8 : RowOK .a01 8 .r1 C_a01_1_00_row8_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row9_candidate : Candidate := ⟨34380991/1000000000, 193279395699/500000000000, 53327596019/500000000000, 58489134167/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row9 : RowOK .a01 9 .r1 C_a01_1_00_row9_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row10_candidate : Candidate := ⟨8608819/250000000, 193377194503/500000000000, 3335869819/31250000000, 11696337149/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row10 : RowOK .a01 10 .r1 C_a01_1_00_row10_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row11_candidate : Candidate := ⟨8622397/250000000, 96737437347/250000000000, 26710092119/250000000000, 11694853079/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row11 : RowOK .a01 11 .r1 C_a01_1_00_row11_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row12_candidate : Candidate := ⟨3454393/100000000, 387144890411/1000000000000, 855462361/8000000000, 29233435957/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row12 : RowOK .a01 12 .r1 C_a01_1_00_row12_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row13_candidate : Candidate := ⟨34598301/1000000000, 96834951623/250000000000, 107025114439/1000000000000, 58459505663/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row13 : RowOK .a01 13 .r1 C_a01_1_00_row13_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row14_candidate : Candidate := ⟨8660439/250000000, 387486926007/1000000000000, 107117326697/1000000000000, 58457338369/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row14 : RowOK .a01 14 .r1 C_a01_1_00_row14_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row15_candidate : Candidate := ⟨6939237/200000000, 193840733069/500000000000, 107209432181/1000000000000, 58450018699/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row15 : RowOK .a01 15 .r1 C_a01_1_00_row15_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row16_candidate : Candidate := ⟨17375321/500000000, 1939378881/5000000000, 838292431/7812500000, 29221363281/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row16 : RowOK .a01 16 .r1 C_a01_1_00_row16_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row17_candidate : Candidate := ⟨4350641/125000000, 388069862307/1000000000000, 107393323937/1000000000000, 58435461541/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row17 : RowOK .a01 17 .r1 C_a01_1_00_row17_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row18_candidate : Candidate := ⟨17429821/500000000, 388263718917/1000000000000, 53742555381/500000000000, 5842822399/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row18 : RowOK .a01 18 .r1 C_a01_1_00_row18_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_1_00_row19_candidate : Candidate := ⟨17457093/500000000, 388457357941/1000000000000, 107576791919/1000000000000, 58421013107/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_1_00_row19 : RowOK .a01 19 .r1 C_a01_1_00_row19_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

theorem C_a01_1_00 : ChunkOK .a01 .r1 0 20 := by
  intro j hj
  fin_cases j
  · exact ⟨_, C_a01_1_00_row0⟩
  · exact ⟨_, C_a01_1_00_row1⟩
  · exact ⟨_, C_a01_1_00_row2⟩
  · exact ⟨_, C_a01_1_00_row3⟩
  · exact ⟨_, C_a01_1_00_row4⟩
  · exact ⟨_, C_a01_1_00_row5⟩
  · exact ⟨_, C_a01_1_00_row6⟩
  · exact ⟨_, C_a01_1_00_row7⟩
  · exact ⟨_, C_a01_1_00_row8⟩
  · exact ⟨_, C_a01_1_00_row9⟩
  · exact ⟨_, C_a01_1_00_row10⟩
  · exact ⟨_, C_a01_1_00_row11⟩
  · exact ⟨_, C_a01_1_00_row12⟩
  · exact ⟨_, C_a01_1_00_row13⟩
  · exact ⟨_, C_a01_1_00_row14⟩
  · exact ⟨_, C_a01_1_00_row15⟩
  · exact ⟨_, C_a01_1_00_row16⟩
  · exact ⟨_, C_a01_1_00_row17⟩
  · exact ⟨_, C_a01_1_00_row18⟩
  · exact ⟨_, C_a01_1_00_row19⟩

#check C_a01_1_00
#print axioms C_a01_1_00

end BFAbsolute.Cert.TailRows
