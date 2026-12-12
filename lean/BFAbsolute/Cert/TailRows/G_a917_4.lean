import BFAbsolute.Cert.TailRows.C_a917_4_00
import BFAbsolute.Cert.TailRows.C_a917_4_01
import BFAbsolute.Cert.TailRows.C_a917_4_02
import BFAbsolute.Cert.TailRows.C_a917_4_03
import BFAbsolute.Cert.TailRows.C_a917_4_04
import BFAbsolute.Cert.TailRows.C_a917_4_05
import BFAbsolute.Cert.TailRows.C_a917_4_06
import BFAbsolute.Cert.TailRows.C_a917_4_07
import BFAbsolute.Cert.TailRows.C_a917_4_08
import BFAbsolute.Cert.TailRows.C_a917_4_09
import BFAbsolute.Cert.TailRows.C_a917_4_10
import BFAbsolute.Cert.TailRows.C_a917_4_11
import BFAbsolute.Cert.TailRows.C_a917_4_12
import BFAbsolute.Cert.TailRows.C_a917_4_13
import BFAbsolute.Cert.TailRows.C_a917_4_14
import BFAbsolute.Cert.TailRows.C_a917_4_15
import BFAbsolute.Cert.TailRows.C_a917_4_16
import BFAbsolute.Cert.TailRows.C_a917_4_17
import BFAbsolute.Cert.TailRows.C_a917_4_18
import BFAbsolute.Cert.TailRows.C_a917_4_19
import BFAbsolute.Cert.TailRows.C_a917_4_20
import BFAbsolute.Cert.TailRows.C_a917_4_21
import BFAbsolute.Cert.TailRows.C_a917_4_22
import BFAbsolute.Cert.TailRows.C_a917_4_23
import BFAbsolute.Cert.TailRows.C_a917_4_24
import BFAbsolute.Cert.TailRows.C_a917_4_25
import BFAbsolute.Cert.TailRows.C_a917_4_26
import BFAbsolute.Cert.TailRows.C_a917_4_27
import BFAbsolute.Cert.TailRows.C_a917_4_28
import BFAbsolute.Cert.TailRows.C_a917_4_29
import BFAbsolute.Cert.TailRows.C_a917_4_30
import BFAbsolute.Cert.TailRows.C_a917_4_31
import BFAbsolute.Cert.TailRows.C_a917_4_32
import BFAbsolute.Cert.TailRows.C_a917_4_33
import BFAbsolute.Cert.TailRows.C_a917_4_34
import BFAbsolute.Cert.TailRows.C_a917_4_35
import BFAbsolute.Cert.TailRows.C_a917_4_36
import BFAbsolute.Cert.TailRows.C_a917_4_37
import BFAbsolute.Cert.TailRows.C_a917_4_38
import BFAbsolute.Cert.TailRows.C_a917_4_39
import BFAbsolute.Cert.TailRows.C_a917_4_40
import BFAbsolute.Cert.TailRows.C_a917_4_41
import BFAbsolute.Cert.TailRows.C_a917_4_42
import BFAbsolute.Cert.TailRows.C_a917_4_43
import BFAbsolute.Cert.TailRows.C_a917_4_44
import BFAbsolute.Cert.TailRows.C_a917_4_45
import BFAbsolute.Cert.TailRows.C_a917_4_46
import BFAbsolute.Cert.TailRows.C_a917_4_47
import BFAbsolute.Cert.TailRows.C_a917_4_48
import BFAbsolute.Cert.TailRows.C_a917_4_49

namespace BFAbsolute.Cert.TailRows
open BFAbsolute.Tail BFAbsolute.Cert.CellArithmetic
theorem group_a917_4 (t : Fin 50) : ChunkOK .a917 .r4 (20 * t.val) 20 := by
  fin_cases t
  · exact C_a917_4_00
  · exact C_a917_4_01
  · exact C_a917_4_02
  · exact C_a917_4_03
  · exact C_a917_4_04
  · exact C_a917_4_05
  · exact C_a917_4_06
  · exact C_a917_4_07
  · exact C_a917_4_08
  · exact C_a917_4_09
  · exact C_a917_4_10
  · exact C_a917_4_11
  · exact C_a917_4_12
  · exact C_a917_4_13
  · exact C_a917_4_14
  · exact C_a917_4_15
  · exact C_a917_4_16
  · exact C_a917_4_17
  · exact C_a917_4_18
  · exact C_a917_4_19
  · exact C_a917_4_20
  · exact C_a917_4_21
  · exact C_a917_4_22
  · exact C_a917_4_23
  · exact C_a917_4_24
  · exact C_a917_4_25
  · exact C_a917_4_26
  · exact C_a917_4_27
  · exact C_a917_4_28
  · exact C_a917_4_29
  · exact C_a917_4_30
  · exact C_a917_4_31
  · exact C_a917_4_32
  · exact C_a917_4_33
  · exact C_a917_4_34
  · exact C_a917_4_35
  · exact C_a917_4_36
  · exact C_a917_4_37
  · exact C_a917_4_38
  · exact C_a917_4_39
  · exact C_a917_4_40
  · exact C_a917_4_41
  · exact C_a917_4_42
  · exact C_a917_4_43
  · exact C_a917_4_44
  · exact C_a917_4_45
  · exact C_a917_4_46
  · exact C_a917_4_47
  · exact C_a917_4_48
  · exact C_a917_4_49

#check group_a917_4
#print axioms group_a917_4

end BFAbsolute.Cert.TailRows
