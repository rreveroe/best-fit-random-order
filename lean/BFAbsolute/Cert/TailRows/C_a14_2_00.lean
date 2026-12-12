import BFAbsolute.Cert.TableCoverage
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic


private def C_a14_2_00_row0_candidate : Candidate := ⟨2083303/62500000, 190332596149/500000000000, 21283849843/200000000000, 28712127131/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row0 : RowOK .a14 0 .r2 C_a14_2_00_row0_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row1_candidate : Candidate := ⟨267029/8000000, 380885177687/1000000000000, 106458695401/1000000000000, 5741273553/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row1 : RowOK .a14 1 .r2 C_a14_2_00_row1_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row2_candidate : Candidate := ⟨33413423/1000000000, 190527884703/500000000000, 53249064839/500000000000, 28703174433/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row2 : RowOK .a14 2 .r2 C_a14_2_00_row2_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row3_candidate : Candidate := ⟨33459283/1000000000, 381275802981/1000000000000, 106537552059/1000000000000, 3587178631/62500000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row3 : RowOK .a14 3 .r2 C_a14_2_00_row3_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row4_candidate : Candidate := ⟨6701037/200000000, 381495834493/1000000000000, 20815813/195312500, 57383384419/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row4 : RowOK .a14 4 .r2 C_a14_2_00_row4_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row5_candidate : Candidate := ⟨33551129/1000000000, 190857931889/500000000000, 53308180597/500000000000, 57371927893/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row5 : RowOK .a14 5 .r2 C_a14_2_00_row5_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row6_candidate : Candidate := ⟨8399279/250000000, 381935896599/1000000000000, 53327873987/500000000000, 57360488199/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row6 : RowOK .a14 6 .r2 C_a14_2_00_row6_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row7_candidate : Candidate := ⟨4205393/125000000, 382155920927/1000000000000, 53347561457/500000000000, 1146981323/20000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row7 : RowOK .a14 7 .r2 C_a14_2_00_row7_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row8_candidate : Candidate := ⟨16844607/500000000, 382375942533/1000000000000, 26683621507/250000000000, 57337661427/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row8 : RowOK .a14 8 .r2 C_a14_2_00_row8_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row9_candidate : Candidate := ⟨8431057/250000000, 95636644171/250000000000, 10677383733/100000000000, 28665689213/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row9 : RowOK .a14 9 .r2 C_a14_2_00_row9_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row10_candidate : Candidate := ⟨16885191/500000000, 38276665001/100000000000, 106813176833/1000000000000, 28660001011/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row10 : RowOK .a14 10 .r2 C_a14_2_00_row10_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row11_candidate : Candidate := ⟨16908289/500000000, 382986720063/1000000000000, 106852504551/1000000000000, 11461728623/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row11 : RowOK .a14 11 .r2 C_a14_2_00_row11_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row12_candidate : Candidate := ⟨33862817/1000000000, 191603396293/500000000000, 106891820497/1000000000000, 14324325347/250000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row12 : RowOK .a14 12 .r2 C_a14_2_00_row12_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row13_candidate : Candidate := ⟨16954549/500000000, 766853723/2000000000, 53465562343/500000000000, 28642988637/500000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row13 : RowOK .a14 13 .r2 C_a14_2_00_row13_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row14_candidate : Candidate := ⟨33955421/1000000000, 95911731661/250000000000, 10697041713/100000000000, 3579666927/62500000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row14 : RowOK .a14 14 .r2 C_a14_2_00_row14_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row15_candidate : Candidate := ⟨34001787/1000000000, 383866993747/1000000000000, 107009697843/1000000000000, 57263381747/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row15 : RowOK .a14 15 .r2 C_a14_2_00_row15_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row16_candidate : Candidate := ⟨34037017/1000000000, 48004708127/125000000000, 107048966839/1000000000000, 11451440879/200000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row16 : RowOK .a14 16 .r2 C_a14_2_00_row16_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row17_candidate : Candidate := ⟨34083467/1000000000, 15370311257/40000000000, 107088224131/1000000000000, 57245944367/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row17 : RowOK .a14 17 .r2 C_a14_2_00_row17_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row18_candidate : Candidate := ⟨853249/25000000, 38447789923/100000000000, 107127469733/1000000000000, 5723470187/100000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row18 : RowOK .a14 18 .r2 C_a14_2_00_row18_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

private def C_a14_2_00_row19_candidate : Candidate := ⟨6835299/200000000, 19234900619/50000000000, 53583351829/500000000000, 57223477331/1000000000000⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem C_a14_2_00_row19 : RowOK .a14 19 .r2 C_a14_2_00_row19_candidate := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

theorem C_a14_2_00 : ChunkOK .a14 .r2 0 20 := by
  intro j hj
  fin_cases j
  · exact ⟨_, C_a14_2_00_row0⟩
  · exact ⟨_, C_a14_2_00_row1⟩
  · exact ⟨_, C_a14_2_00_row2⟩
  · exact ⟨_, C_a14_2_00_row3⟩
  · exact ⟨_, C_a14_2_00_row4⟩
  · exact ⟨_, C_a14_2_00_row5⟩
  · exact ⟨_, C_a14_2_00_row6⟩
  · exact ⟨_, C_a14_2_00_row7⟩
  · exact ⟨_, C_a14_2_00_row8⟩
  · exact ⟨_, C_a14_2_00_row9⟩
  · exact ⟨_, C_a14_2_00_row10⟩
  · exact ⟨_, C_a14_2_00_row11⟩
  · exact ⟨_, C_a14_2_00_row12⟩
  · exact ⟨_, C_a14_2_00_row13⟩
  · exact ⟨_, C_a14_2_00_row14⟩
  · exact ⟨_, C_a14_2_00_row15⟩
  · exact ⟨_, C_a14_2_00_row16⟩
  · exact ⟨_, C_a14_2_00_row17⟩
  · exact ⟨_, C_a14_2_00_row18⟩
  · exact ⟨_, C_a14_2_00_row19⟩

#check C_a14_2_00
#print axioms C_a14_2_00

end BFAbsolute.Cert.TailRows
