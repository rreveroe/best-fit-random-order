import BFAbsolute.Cert.TailRows.C_a917_0_00
import BFAbsolute.Cert.TailRows.C_a917_0_01
import BFAbsolute.Cert.TailRows.C_a917_0_02
import BFAbsolute.Cert.TailRows.C_a917_0_03
import BFAbsolute.Cert.TailRows.C_a917_0_04
import BFAbsolute.Cert.TailRows.C_a917_0_05
import BFAbsolute.Cert.TailRows.C_a917_0_06
import BFAbsolute.Cert.TailRows.C_a917_0_07
import BFAbsolute.Cert.TailRows.C_a917_0_08
import BFAbsolute.Cert.TailRows.C_a917_0_09
import BFAbsolute.Cert.TailRows.C_a917_0_10
import BFAbsolute.Cert.TailRows.C_a917_0_11
import BFAbsolute.Cert.TailRows.C_a917_0_12
import BFAbsolute.Cert.TailRows.C_a917_0_13
import BFAbsolute.Cert.TailRows.C_a917_0_14
import BFAbsolute.Cert.TailRows.C_a917_0_15
import BFAbsolute.Cert.TailRows.C_a917_0_16
import BFAbsolute.Cert.TailRows.C_a917_0_17
import BFAbsolute.Cert.TailRows.C_a917_0_18
import BFAbsolute.Cert.TailRows.C_a917_0_19
import BFAbsolute.Cert.TailRows.C_a917_0_20
import BFAbsolute.Cert.TailRows.C_a917_0_21
import BFAbsolute.Cert.TailRows.C_a917_0_22
import BFAbsolute.Cert.TailRows.C_a917_0_23
import BFAbsolute.Cert.TailRows.C_a917_0_24
import BFAbsolute.Cert.TailRows.C_a917_0_25
import BFAbsolute.Cert.TailRows.C_a917_0_26
import BFAbsolute.Cert.TailRows.C_a917_0_27
import BFAbsolute.Cert.TailRows.C_a917_0_28
import BFAbsolute.Cert.TailRows.C_a917_0_29
import BFAbsolute.Cert.TailRows.C_a917_0_30
import BFAbsolute.Cert.TailRows.C_a917_0_31
import BFAbsolute.Cert.TailRows.C_a917_0_32
import BFAbsolute.Cert.TailRows.C_a917_0_33
import BFAbsolute.Cert.TailRows.C_a917_0_34
import BFAbsolute.Cert.TailRows.C_a917_0_35
import BFAbsolute.Cert.TailRows.C_a917_0_36
import BFAbsolute.Cert.TailRows.C_a917_0_37
import BFAbsolute.Cert.TailRows.C_a917_0_38
import BFAbsolute.Cert.TailRows.C_a917_0_39
import BFAbsolute.Cert.TailRows.C_a917_0_40
import BFAbsolute.Cert.TailRows.C_a917_0_41
import BFAbsolute.Cert.TailRows.C_a917_0_42
import BFAbsolute.Cert.TailRows.C_a917_0_43
import BFAbsolute.Cert.TailRows.C_a917_0_44
import BFAbsolute.Cert.TailRows.C_a917_0_45
import BFAbsolute.Cert.TailRows.C_a917_0_46
import BFAbsolute.Cert.TailRows.C_a917_0_47
import BFAbsolute.Cert.TailRows.C_a917_0_48
import BFAbsolute.Cert.TailRows.C_a917_0_49

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
theorem group_a917_0 (t : Fin 50) : ChunkOK .a917 .r0 (20 * t.val) 20 := by
  fin_cases t
  · exact C_a917_0_00
  · exact C_a917_0_01
  · exact C_a917_0_02
  · exact C_a917_0_03
  · exact C_a917_0_04
  · exact C_a917_0_05
  · exact C_a917_0_06
  · exact C_a917_0_07
  · exact C_a917_0_08
  · exact C_a917_0_09
  · exact C_a917_0_10
  · exact C_a917_0_11
  · exact C_a917_0_12
  · exact C_a917_0_13
  · exact C_a917_0_14
  · exact C_a917_0_15
  · exact C_a917_0_16
  · exact C_a917_0_17
  · exact C_a917_0_18
  · exact C_a917_0_19
  · exact C_a917_0_20
  · exact C_a917_0_21
  · exact C_a917_0_22
  · exact C_a917_0_23
  · exact C_a917_0_24
  · exact C_a917_0_25
  · exact C_a917_0_26
  · exact C_a917_0_27
  · exact C_a917_0_28
  · exact C_a917_0_29
  · exact C_a917_0_30
  · exact C_a917_0_31
  · exact C_a917_0_32
  · exact C_a917_0_33
  · exact C_a917_0_34
  · exact C_a917_0_35
  · exact C_a917_0_36
  · exact C_a917_0_37
  · exact C_a917_0_38
  · exact C_a917_0_39
  · exact C_a917_0_40
  · exact C_a917_0_41
  · exact C_a917_0_42
  · exact C_a917_0_43
  · exact C_a917_0_44
  · exact C_a917_0_45
  · exact C_a917_0_46
  · exact C_a917_0_47
  · exact C_a917_0_48
  · exact C_a917_0_49

#check group_a917_0
#print axioms group_a917_0

end BFAbsolute.Cert.TailRows
