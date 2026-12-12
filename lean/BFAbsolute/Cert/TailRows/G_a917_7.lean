import BFAbsolute.Cert.TailRows.C_a917_7_00
import BFAbsolute.Cert.TailRows.C_a917_7_01
import BFAbsolute.Cert.TailRows.C_a917_7_02
import BFAbsolute.Cert.TailRows.C_a917_7_03
import BFAbsolute.Cert.TailRows.C_a917_7_04
import BFAbsolute.Cert.TailRows.C_a917_7_05
import BFAbsolute.Cert.TailRows.C_a917_7_06
import BFAbsolute.Cert.TailRows.C_a917_7_07
import BFAbsolute.Cert.TailRows.C_a917_7_08
import BFAbsolute.Cert.TailRows.C_a917_7_09
import BFAbsolute.Cert.TailRows.C_a917_7_10
import BFAbsolute.Cert.TailRows.C_a917_7_11
import BFAbsolute.Cert.TailRows.C_a917_7_12
import BFAbsolute.Cert.TailRows.C_a917_7_13
import BFAbsolute.Cert.TailRows.C_a917_7_14
import BFAbsolute.Cert.TailRows.C_a917_7_15
import BFAbsolute.Cert.TailRows.C_a917_7_16
import BFAbsolute.Cert.TailRows.C_a917_7_17
import BFAbsolute.Cert.TailRows.C_a917_7_18
import BFAbsolute.Cert.TailRows.C_a917_7_19
import BFAbsolute.Cert.TailRows.C_a917_7_20
import BFAbsolute.Cert.TailRows.C_a917_7_21
import BFAbsolute.Cert.TailRows.C_a917_7_22
import BFAbsolute.Cert.TailRows.C_a917_7_23
import BFAbsolute.Cert.TailRows.C_a917_7_24
import BFAbsolute.Cert.TailRows.C_a917_7_25
import BFAbsolute.Cert.TailRows.C_a917_7_26
import BFAbsolute.Cert.TailRows.C_a917_7_27
import BFAbsolute.Cert.TailRows.C_a917_7_28
import BFAbsolute.Cert.TailRows.C_a917_7_29
import BFAbsolute.Cert.TailRows.C_a917_7_30
import BFAbsolute.Cert.TailRows.C_a917_7_31
import BFAbsolute.Cert.TailRows.C_a917_7_32
import BFAbsolute.Cert.TailRows.C_a917_7_33
import BFAbsolute.Cert.TailRows.C_a917_7_34
import BFAbsolute.Cert.TailRows.C_a917_7_35
import BFAbsolute.Cert.TailRows.C_a917_7_36
import BFAbsolute.Cert.TailRows.C_a917_7_37
import BFAbsolute.Cert.TailRows.C_a917_7_38
import BFAbsolute.Cert.TailRows.C_a917_7_39
import BFAbsolute.Cert.TailRows.C_a917_7_40
import BFAbsolute.Cert.TailRows.C_a917_7_41
import BFAbsolute.Cert.TailRows.C_a917_7_42
import BFAbsolute.Cert.TailRows.C_a917_7_43
import BFAbsolute.Cert.TailRows.C_a917_7_44
import BFAbsolute.Cert.TailRows.C_a917_7_45
import BFAbsolute.Cert.TailRows.C_a917_7_46
import BFAbsolute.Cert.TailRows.C_a917_7_47
import BFAbsolute.Cert.TailRows.C_a917_7_48
import BFAbsolute.Cert.TailRows.C_a917_7_49

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
theorem group_a917_7 (t : Fin 50) : ChunkOK .a917 .r7 (20 * t.val) 20 := by
  fin_cases t
  · exact C_a917_7_00
  · exact C_a917_7_01
  · exact C_a917_7_02
  · exact C_a917_7_03
  · exact C_a917_7_04
  · exact C_a917_7_05
  · exact C_a917_7_06
  · exact C_a917_7_07
  · exact C_a917_7_08
  · exact C_a917_7_09
  · exact C_a917_7_10
  · exact C_a917_7_11
  · exact C_a917_7_12
  · exact C_a917_7_13
  · exact C_a917_7_14
  · exact C_a917_7_15
  · exact C_a917_7_16
  · exact C_a917_7_17
  · exact C_a917_7_18
  · exact C_a917_7_19
  · exact C_a917_7_20
  · exact C_a917_7_21
  · exact C_a917_7_22
  · exact C_a917_7_23
  · exact C_a917_7_24
  · exact C_a917_7_25
  · exact C_a917_7_26
  · exact C_a917_7_27
  · exact C_a917_7_28
  · exact C_a917_7_29
  · exact C_a917_7_30
  · exact C_a917_7_31
  · exact C_a917_7_32
  · exact C_a917_7_33
  · exact C_a917_7_34
  · exact C_a917_7_35
  · exact C_a917_7_36
  · exact C_a917_7_37
  · exact C_a917_7_38
  · exact C_a917_7_39
  · exact C_a917_7_40
  · exact C_a917_7_41
  · exact C_a917_7_42
  · exact C_a917_7_43
  · exact C_a917_7_44
  · exact C_a917_7_45
  · exact C_a917_7_46
  · exact C_a917_7_47
  · exact C_a917_7_48
  · exact C_a917_7_49

#check group_a917_7
#print axioms group_a917_7

end BFAbsolute.Cert.TailRows
