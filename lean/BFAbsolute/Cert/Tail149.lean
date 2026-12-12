import BFAbsolute.Cert.TailRows.RouteBAll

namespace BFAbsolute

/-- ABS-T149: the uniform labelled Best-Fit bound on every OPT layer from
149 onward. The finite certificate is checked independently of the input. -/
theorem up_from_149 (k : ℕ) (hk : 149 ≤ k) :
    BFShared.Up k ≤ (149999 / 100000 : ℝ) :=
  Cert.CellArithmetic.up_from_149_of_certified_rows Cert.TailRows.bands149 k hk

end BFAbsolute

#check BFAbsolute.up_from_149
#print axioms BFAbsolute.up_from_149
