import BFAbsolute

#check BFAbsolute.Cert.TailRows.bands149
#print axioms BFAbsolute.Cert.TailRows.bands149
#check BFAbsolute.up_from_149
#print axioms BFAbsolute.up_from_149
#check BFAbsolute.global_upper
#print axioms BFAbsolute.global_upper

example : ∀ k : ℕ, 149 ≤ k → BFShared.Up k ≤ (149999 / 100000 : ℝ) :=
  BFAbsolute.up_from_149
example : BFShared.R ≤ (34 / 21 : ℝ) := BFAbsolute.global_upper
