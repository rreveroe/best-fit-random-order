import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step00
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step06
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step12
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step18
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step24
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step30
import BFAbsolute.Cert.TailIntervals.a917_965_1000.Step36
import BFAbsolute.Cert.TailIntervalAffine

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a917_965_1000

theorem affine : AffineBetween .a917 965 999 :=
  affineBetween_of_branches .a917 965 999 (by decide)

theorem upperTable : UpperTable table3 .a917 965 999 scale 42 H := by
  apply upperTable_of_steps affine (by intro s; change scale ≤ L00.get s; fin_cases s <;> decide)
  intro j
  fin_cases j
  · exact step00
  · exact step01
  · exact step02
  · exact step03
  · exact step04
  · exact step05
  · exact step06
  · exact step07
  · exact step08
  · exact step09
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25
  · exact step26
  · exact step27
  · exact step28
  · exact step29
  · exact step30
  · exact step31
  · exact step32
  · exact step33
  · exact step34
  · exact step35
  · exact step36
  · exact step37
  · exact step38
  · exact step39
  · exact step40
  · exact step41

end BFAbsolute.Cert.TailIntervals.a917_965_1000
