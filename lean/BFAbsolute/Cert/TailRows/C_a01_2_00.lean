import BFAbsolute.Cert.TableCoverage
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic


private def C_a01_2_00_row0_candidate : Candidate := ⟨2119037/62500000, 76967278021/200000000000, 105816509459/1000000000000, 7319019999/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row0 : RowOK .a01 0 .r2 C_a01_2_00_row0_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row1_candidate : Candidate := ⟨3395021/100000000, 38505340579/100000000000, 105855901741/1000000000000, 29270055597/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row1 : RowOK .a01 1 .r2 C_a01_2_00_row1_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row2_candidate : Candidate := ⟨33995869/1000000000, 38527041811/100000000000, 26473820459/250000000000, 58528078627/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row2 : RowOK .a01 2 .r2 C_a01_2_00_row2_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row3_candidate : Candidate := ⟨34041571/1000000000, 15419497549/40000000000, 105934649759/1000000000000, 29258030777/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row3 : RowOK .a01 3 .r2 C_a01_2_00_row3_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row4_candidate : Candidate := ⟨6817463/200000000, 48213057693/125000000000, 26493501381/250000000000, 5850406043/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row4 : RowOK .a01 4 .r2 C_a01_2_00_row4_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row5_candidate : Candidate := ⟨341331/10000000, 385921480491/1000000000000, 21202669829/200000000000, 5849207571/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row5 : RowOK .a01 5 .r2 C_a01_2_00_row5_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row6_candidate : Candidate := ⟨2136183/62500000, 386138507203/1000000000000, 53026340317/500000000000, 29240053329/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row6 : RowOK .a01 6 .r2 C_a01_2_00_row6_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row7_candidate : Candidate := ⟨3421393/100000000, 386307711679/1000000000000, 106092000007/1000000000000, 14618339003/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row7 : RowOK .a01 7 .r2 C_a01_2_00_row7_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row8_candidate : Candidate := ⟨17129921/500000000, 386524796987/1000000000000, 106131307277/1000000000000, 2338456521/40000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row8 : RowOK .a01 8 .r2 C_a01_2_00_row8_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row9_candidate : Candidate := ⟨8576449/250000000, 386741883587/1000000000000, 53085301229/500000000000, 29224743137/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row9 : RowOK .a01 9 .r2 C_a01_2_00_row9_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row10_candidate : Candidate := ⟨2146987/62500000, 386958971307/1000000000000, 106209885563/1000000000000, 58437575817/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row10 : RowOK .a01 10 .r2 C_a01_2_00_row10_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row11_candidate : Candidate := ⟨3439783/100000000, 387176059977/1000000000000, 106249156607/1000000000000, 58425681711/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row11 : RowOK .a01 11 .r2 C_a01_2_00_row11_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row12_candidate : Candidate := ⟨3444391/100000000, 387393149427/1000000000000, 53144207801/500000000000, 29206902007/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row12 : RowOK .a01 12 .r2 C_a01_2_00_row12_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row13_candidate : Candidate := ⟨34490033/1000000000, 96902561339/250000000000, 106327662563/1000000000000, 58401942393/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row13 : RowOK .a01 13 .r2 C_a01_2_00_row13_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row14_candidate : Candidate := ⟨17262627/500000000, 193889760073/500000000000, 3323965547/31250000000, 58395290783/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row14 : RowOK .a01 14 .r2 C_a01_2_00_row14_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row15_candidate : Candidate := ⟨34571461/1000000000, 387996672183/1000000000000, 53203060219/500000000000, 14595863991/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row15 : RowOK .a01 15 .r2 C_a01_2_00_row15_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row16_candidate : Candidate := ⟨34617711/1000000000, 194106915059/500000000000, 53222665689/500000000000, 29185818697/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row16 : RowOK .a01 16 .r2 C_a01_2_00_row16_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row17_candidate : Candidate := ⟨34664003/1000000000, 388430987917/1000000000000, 106484530339/1000000000000, 91187243/1562500000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row17 : RowOK .a01 17 .r2 C_a01_2_00_row17_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row18_candidate : Candidate := ⟨34710337/1000000000, 388648145413/1000000000000, 106523717333/1000000000000, 72935063/1250000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row18 : RowOK .a01 18 .r2 C_a01_2_00_row18_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a01_2_00_row19_candidate : Candidate := ⟨17378357/500000000, 388865308281/1000000000000, 852503139/8000000000, 7292035213/125000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a01_2_00_row19 : RowOK .a01 19 .r2 C_a01_2_00_row19_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

theorem C_a01_2_00 : ChunkOK .a01 .r2 0 20 := by
  intro j hj
  fin_cases j
  · exact ⟨_, C_a01_2_00_row0⟩
  · exact ⟨_, C_a01_2_00_row1⟩
  · exact ⟨_, C_a01_2_00_row2⟩
  · exact ⟨_, C_a01_2_00_row3⟩
  · exact ⟨_, C_a01_2_00_row4⟩
  · exact ⟨_, C_a01_2_00_row5⟩
  · exact ⟨_, C_a01_2_00_row6⟩
  · exact ⟨_, C_a01_2_00_row7⟩
  · exact ⟨_, C_a01_2_00_row8⟩
  · exact ⟨_, C_a01_2_00_row9⟩
  · exact ⟨_, C_a01_2_00_row10⟩
  · exact ⟨_, C_a01_2_00_row11⟩
  · exact ⟨_, C_a01_2_00_row12⟩
  · exact ⟨_, C_a01_2_00_row13⟩
  · exact ⟨_, C_a01_2_00_row14⟩
  · exact ⟨_, C_a01_2_00_row15⟩
  · exact ⟨_, C_a01_2_00_row16⟩
  · exact ⟨_, C_a01_2_00_row17⟩
  · exact ⟨_, C_a01_2_00_row18⟩
  · exact ⟨_, C_a01_2_00_row19⟩

#check C_a01_2_00
#print axioms C_a01_2_00

end BFAbsolute.Cert.TailRows
