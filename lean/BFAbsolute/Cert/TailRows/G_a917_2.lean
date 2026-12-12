import BFAbsolute.Cert.TailRows.C_a917_2_00
import BFAbsolute.Cert.TailRows.C_a917_2_01
import BFAbsolute.Cert.TailRows.C_a917_2_02
import BFAbsolute.Cert.TailRows.C_a917_2_03
import BFAbsolute.Cert.TailRows.C_a917_2_04
import BFAbsolute.Cert.TailRows.C_a917_2_05
import BFAbsolute.Cert.TailRows.C_a917_2_06
import BFAbsolute.Cert.TailRows.C_a917_2_07
import BFAbsolute.Cert.TailRows.C_a917_2_08
import BFAbsolute.Cert.TailRows.C_a917_2_09
import BFAbsolute.Cert.TailRows.C_a917_2_10
import BFAbsolute.Cert.TailRows.C_a917_2_11
import BFAbsolute.Cert.TailRows.C_a917_2_12
import BFAbsolute.Cert.TailRows.C_a917_2_13
import BFAbsolute.Cert.TailRows.C_a917_2_14
import BFAbsolute.Cert.TailRows.C_a917_2_15
import BFAbsolute.Cert.TailRows.C_a917_2_16
import BFAbsolute.Cert.TailRows.C_a917_2_17
import BFAbsolute.Cert.TailRows.C_a917_2_18
import BFAbsolute.Cert.TailRows.C_a917_2_19
import BFAbsolute.Cert.TailRows.C_a917_2_20
import BFAbsolute.Cert.TailRows.C_a917_2_21
import BFAbsolute.Cert.TailRows.C_a917_2_22
import BFAbsolute.Cert.TailRows.C_a917_2_23
import BFAbsolute.Cert.TailRows.C_a917_2_24
import BFAbsolute.Cert.TailRows.C_a917_2_25
import BFAbsolute.Cert.TailRows.C_a917_2_26
import BFAbsolute.Cert.TailRows.C_a917_2_27
import BFAbsolute.Cert.TailRows.C_a917_2_28
import BFAbsolute.Cert.TailRows.C_a917_2_29
import BFAbsolute.Cert.TailRows.C_a917_2_30
import BFAbsolute.Cert.TailRows.C_a917_2_31
import BFAbsolute.Cert.TailRows.C_a917_2_32
import BFAbsolute.Cert.TailRows.C_a917_2_33
import BFAbsolute.Cert.TailRows.C_a917_2_34
import BFAbsolute.Cert.TailRows.C_a917_2_35
import BFAbsolute.Cert.TailRows.C_a917_2_36
import BFAbsolute.Cert.TailRows.C_a917_2_37
import BFAbsolute.Cert.TailRows.C_a917_2_38
import BFAbsolute.Cert.TailRows.C_a917_2_39
import BFAbsolute.Cert.TailRows.C_a917_2_40
import BFAbsolute.Cert.TailRows.C_a917_2_41
import BFAbsolute.Cert.TailRows.C_a917_2_42
import BFAbsolute.Cert.TailRows.C_a917_2_43
import BFAbsolute.Cert.TailRows.C_a917_2_44
import BFAbsolute.Cert.TailRows.C_a917_2_45
import BFAbsolute.Cert.TailRows.C_a917_2_46
import BFAbsolute.Cert.TailRows.C_a917_2_47
import BFAbsolute.Cert.TailRows.C_a917_2_48
import BFAbsolute.Cert.TailRows.C_a917_2_49

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
theorem group_a917_2 (t : Fin 50) : ChunkOK .a917 .r2 (20 * t.val) 20 := by
  fin_cases t
  · exact C_a917_2_00
  · exact C_a917_2_01
  · exact C_a917_2_02
  · exact C_a917_2_03
  · exact C_a917_2_04
  · exact C_a917_2_05
  · exact C_a917_2_06
  · exact C_a917_2_07
  · exact C_a917_2_08
  · exact C_a917_2_09
  · exact C_a917_2_10
  · exact C_a917_2_11
  · exact C_a917_2_12
  · exact C_a917_2_13
  · exact C_a917_2_14
  · exact C_a917_2_15
  · exact C_a917_2_16
  · exact C_a917_2_17
  · exact C_a917_2_18
  · exact C_a917_2_19
  · exact C_a917_2_20
  · exact C_a917_2_21
  · exact C_a917_2_22
  · exact C_a917_2_23
  · exact C_a917_2_24
  · exact C_a917_2_25
  · exact C_a917_2_26
  · exact C_a917_2_27
  · exact C_a917_2_28
  · exact C_a917_2_29
  · exact C_a917_2_30
  · exact C_a917_2_31
  · exact C_a917_2_32
  · exact C_a917_2_33
  · exact C_a917_2_34
  · exact C_a917_2_35
  · exact C_a917_2_36
  · exact C_a917_2_37
  · exact C_a917_2_38
  · exact C_a917_2_39
  · exact C_a917_2_40
  · exact C_a917_2_41
  · exact C_a917_2_42
  · exact C_a917_2_43
  · exact C_a917_2_44
  · exact C_a917_2_45
  · exact C_a917_2_46
  · exact C_a917_2_47
  · exact C_a917_2_48
  · exact C_a917_2_49

#check group_a917_2
#print axioms group_a917_2

end BFAbsolute.Cert.TailRows
