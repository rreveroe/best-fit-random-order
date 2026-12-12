import BFAbsolute.Cert.TailIntervals.a01_112_121.Data

open BFAbsolute.Tail BFAbsolute.Cert BFAbsolute.Cert.CellArithmetic BFAbsolute.Cert.TailIntervalMass
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace BFAbsolute.Cert.TailIntervals.a01_112_121

theorem step00 : EndpointStep .a01 112 120 L00.get L01.get := by
  decide +kernel

theorem step01 : EndpointStep .a01 112 120 L01.get L02.get := by
  decide +kernel

theorem step02 : EndpointStep .a01 112 120 L02.get L03.get := by
  decide +kernel

theorem step03 : EndpointStep .a01 112 120 L03.get L04.get := by
  decide +kernel

theorem step04 : EndpointStep .a01 112 120 L04.get L05.get := by
  decide +kernel

theorem step05 : EndpointStep .a01 112 120 L05.get L06.get := by
  decide +kernel


end BFAbsolute.Cert.TailIntervals.a01_112_121
