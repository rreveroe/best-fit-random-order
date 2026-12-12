import BFAbsolute.Cert.TableCoverage
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic


private def C_a01_0_00_row0_candidate : Candidate := ⟨2119037/62500000, 76967278021/200000000000, 105816509459/1000000000000, 7319019999/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row0 : RowOK .a01 0 .r0 C_a01_0_00_row0_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row1_candidate : Candidate := ⟨33942541/1000000000, 384938832889/1000000000000, 10591013573/100000000000, 11710174971/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row1 : RowOK .a01 1 .r0 C_a01_0_00_row1_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row2_candidate : Candidate := ⟨33980561/1000000000, 2406509197/6250000000, 106003651487/1000000000000, 11709915533/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row2 : RowOK .a01 2 .r0 C_a01_0_00_row2_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row3_candidate : Candidate := ⟨8504663/250000000, 96286076323/250000000000, 4243882281/40000000000, 5854826851/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row3 : RowOK .a01 3 .r0 C_a01_0_00_row3_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row4_candidate : Candidate := ⟨6811363/200000000, 192623669701/500000000000, 53095176319/500000000000, 1463673677/25000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row4 : RowOK .a01 4 .r0 C_a01_0_00_row4_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row5_candidate : Candidate := ⟨681901/20000000, 385350573131/1000000000000, 106283538619/1000000000000, 7318201683/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row5 : RowOK .a01 5 .r0 C_a01_0_00_row5_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row6_candidate : Candidate := ⟨8533339/250000000, 385453999869/1000000000000, 5318830763/50000000000, 58544268149/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row6 : RowOK .a01 6 .r0 C_a01_0_00_row6_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row7_candidate : Candidate := ⟨8540217/250000000, 96377455591/250000000000, 106469582851/1000000000000, 7318514353/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row7 : RowOK .a01 7 .r0 C_a01_0_00_row7_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row8_candidate : Candidate := ⟨17099659/500000000, 77122740341/200000000000, 53281220841/500000000000, 1463668493/25000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row8 : RowOK .a01 8 .r0 C_a01_0_00_row8_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row9_candidate : Candidate := ⟨427973/12500000, 192858888899/500000000000, 53327596019/500000000000, 14636338197/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row9 : RowOK .a01 9 .r0 C_a01_0_00_row9_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row10_candidate : Candidate := ⟨17138217/500000000, 48227756241/125000000000, 3335869819/31250000000, 14635988529/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row10 : RowOK .a01 10 .r0 C_a01_0_00_row10_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row11_candidate : Candidate := ⟨343151/10000000, 77185303477/200000000000, 26710092119/250000000000, 3658908987/62500000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row11 : RowOK .a01 11 .r0 C_a01_0_00_row11_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row12_candidate : Candidate := ⟨34353839/1000000000, 386031185321/1000000000000, 855462361/8000000000, 58541121511/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row12 : RowOK .a01 12 .r0 C_a01_0_00_row12_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row13_candidate : Candidate := ⟨687853/20000000, 24133502947/62500000000, 107025114439/1000000000000, 58539687757/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row13 : RowOK .a01 13 .r0 C_a01_0_00_row13_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row14_candidate : Candidate := ⟨3442059/100000000, 386193308103/1000000000000, 107117326697/1000000000000, 58543441007/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row14 : RowOK .a01 14 .r0 C_a01_0_00_row14_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row15_candidate : Candidate := ⟨17229773/500000000, 3862986187/10000000000, 107209432181/1000000000000, 29270989143/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row15 : RowOK .a01 15 .r0 C_a01_0_00_row15_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row16_candidate : Candidate := ⟨17249287/500000000, 386404121043/1000000000000, 838292431/7812500000, 14635126089/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row16 : RowOK .a01 16 .r0 C_a01_0_00_row16_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row17_candidate : Candidate := ⟨1381507/40000000, 38650982027/100000000000, 107393323937/1000000000000, 14634754729/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row17 : RowOK .a01 17 .r0 C_a01_0_00_row17_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row18_candidate : Candidate := ⟨34576849/1000000000, 193307857831/500000000000, 53742555381/500000000000, 58537522053/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row18 : RowOK .a01 18 .r0 C_a01_0_00_row18_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_0_00_row19_candidate : Candidate := ⟨1081753/31250000, 773443613/2000000000, 107576791919/1000000000000, 58536013857/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_0_00_row19 : RowOK .a01 19 .r0 C_a01_0_00_row19_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

theorem C_a01_0_00 : ChunkOK .a01 .r0 0 20 := by
  intro j hj
  fin_cases j
  · exact ⟨_, C_a01_0_00_row0⟩
  · exact ⟨_, C_a01_0_00_row1⟩
  · exact ⟨_, C_a01_0_00_row2⟩
  · exact ⟨_, C_a01_0_00_row3⟩
  · exact ⟨_, C_a01_0_00_row4⟩
  · exact ⟨_, C_a01_0_00_row5⟩
  · exact ⟨_, C_a01_0_00_row6⟩
  · exact ⟨_, C_a01_0_00_row7⟩
  · exact ⟨_, C_a01_0_00_row8⟩
  · exact ⟨_, C_a01_0_00_row9⟩
  · exact ⟨_, C_a01_0_00_row10⟩
  · exact ⟨_, C_a01_0_00_row11⟩
  · exact ⟨_, C_a01_0_00_row12⟩
  · exact ⟨_, C_a01_0_00_row13⟩
  · exact ⟨_, C_a01_0_00_row14⟩
  · exact ⟨_, C_a01_0_00_row15⟩
  · exact ⟨_, C_a01_0_00_row16⟩
  · exact ⟨_, C_a01_0_00_row17⟩
  · exact ⟨_, C_a01_0_00_row18⟩
  · exact ⟨_, C_a01_0_00_row19⟩

#check C_a01_0_00
#print axioms C_a01_0_00

end BFAbsolute.Cert.TailRows
