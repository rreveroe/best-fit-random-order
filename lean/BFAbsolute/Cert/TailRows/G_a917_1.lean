import BFAbsolute.Cert.TailRows.C_a917_1_00
import BFAbsolute.Cert.TailRows.C_a917_1_01
import BFAbsolute.Cert.TailRows.C_a917_1_02
import BFAbsolute.Cert.TailRows.C_a917_1_03
import BFAbsolute.Cert.TailRows.C_a917_1_04
import BFAbsolute.Cert.TailRows.C_a917_1_05
import BFAbsolute.Cert.TailRows.C_a917_1_06
import BFAbsolute.Cert.TailRows.C_a917_1_07
import BFAbsolute.Cert.TailRows.C_a917_1_08
import BFAbsolute.Cert.TailRows.C_a917_1_09
import BFAbsolute.Cert.TailRows.C_a917_1_10
import BFAbsolute.Cert.TailRows.C_a917_1_11
import BFAbsolute.Cert.TailRows.C_a917_1_12
import BFAbsolute.Cert.TailRows.C_a917_1_13
import BFAbsolute.Cert.TailRows.C_a917_1_14
import BFAbsolute.Cert.TailRows.C_a917_1_15
import BFAbsolute.Cert.TailRows.C_a917_1_16
import BFAbsolute.Cert.TailRows.C_a917_1_17
import BFAbsolute.Cert.TailRows.C_a917_1_18
import BFAbsolute.Cert.TailRows.C_a917_1_19
import BFAbsolute.Cert.TailRows.C_a917_1_20
import BFAbsolute.Cert.TailRows.C_a917_1_21
import BFAbsolute.Cert.TailRows.C_a917_1_22
import BFAbsolute.Cert.TailRows.C_a917_1_23
import BFAbsolute.Cert.TailRows.C_a917_1_24
import BFAbsolute.Cert.TailRows.C_a917_1_25
import BFAbsolute.Cert.TailRows.C_a917_1_26
import BFAbsolute.Cert.TailRows.C_a917_1_27
import BFAbsolute.Cert.TailRows.C_a917_1_28
import BFAbsolute.Cert.TailRows.C_a917_1_29
import BFAbsolute.Cert.TailRows.C_a917_1_30
import BFAbsolute.Cert.TailRows.C_a917_1_31
import BFAbsolute.Cert.TailRows.C_a917_1_32
import BFAbsolute.Cert.TailRows.C_a917_1_33
import BFAbsolute.Cert.TailRows.C_a917_1_34
import BFAbsolute.Cert.TailRows.C_a917_1_35
import BFAbsolute.Cert.TailRows.C_a917_1_36
import BFAbsolute.Cert.TailRows.C_a917_1_37
import BFAbsolute.Cert.TailRows.C_a917_1_38
import BFAbsolute.Cert.TailRows.C_a917_1_39
import BFAbsolute.Cert.TailRows.C_a917_1_40
import BFAbsolute.Cert.TailRows.C_a917_1_41
import BFAbsolute.Cert.TailRows.C_a917_1_42
import BFAbsolute.Cert.TailRows.C_a917_1_43
import BFAbsolute.Cert.TailRows.C_a917_1_44
import BFAbsolute.Cert.TailRows.C_a917_1_45
import BFAbsolute.Cert.TailRows.C_a917_1_46
import BFAbsolute.Cert.TailRows.C_a917_1_47
import BFAbsolute.Cert.TailRows.C_a917_1_48
import BFAbsolute.Cert.TailRows.C_a917_1_49

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
theorem group_a917_1 (t : Fin 50) : ChunkOK .a917 .r1 (20 * t.val) 20 := by
  fin_cases t
  · exact C_a917_1_00
  · exact C_a917_1_01
  · exact C_a917_1_02
  · exact C_a917_1_03
  · exact C_a917_1_04
  · exact C_a917_1_05
  · exact C_a917_1_06
  · exact C_a917_1_07
  · exact C_a917_1_08
  · exact C_a917_1_09
  · exact C_a917_1_10
  · exact C_a917_1_11
  · exact C_a917_1_12
  · exact C_a917_1_13
  · exact C_a917_1_14
  · exact C_a917_1_15
  · exact C_a917_1_16
  · exact C_a917_1_17
  · exact C_a917_1_18
  · exact C_a917_1_19
  · exact C_a917_1_20
  · exact C_a917_1_21
  · exact C_a917_1_22
  · exact C_a917_1_23
  · exact C_a917_1_24
  · exact C_a917_1_25
  · exact C_a917_1_26
  · exact C_a917_1_27
  · exact C_a917_1_28
  · exact C_a917_1_29
  · exact C_a917_1_30
  · exact C_a917_1_31
  · exact C_a917_1_32
  · exact C_a917_1_33
  · exact C_a917_1_34
  · exact C_a917_1_35
  · exact C_a917_1_36
  · exact C_a917_1_37
  · exact C_a917_1_38
  · exact C_a917_1_39
  · exact C_a917_1_40
  · exact C_a917_1_41
  · exact C_a917_1_42
  · exact C_a917_1_43
  · exact C_a917_1_44
  · exact C_a917_1_45
  · exact C_a917_1_46
  · exact C_a917_1_47
  · exact C_a917_1_48
  · exact C_a917_1_49

#check group_a917_1
#print axioms group_a917_1

end BFAbsolute.Cert.TailRows
