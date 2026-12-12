import BFAbsolute.Cert.CertifiedTail

namespace BFAbsolute.Cert.CellArithmetic

open BFAbsolute.Tail

/-- Every checked row in a consecutive range. The source generator may split
or aggregate these propositions without adding any proof premise. -/
def ChunkOK (band : DeficitBand) (regime : Regime) (lo len : ℕ) : Prop :=
  ∀ (j : Fin len) (hj : lo + j.val < 1000),
    ∃ c : Candidate, RowOK band ⟨lo + j.val, hj⟩ regime c

/-- Use exactly the 50 consecutive chunks of 20 per band and regime. This
indexing theorem is only a coverage theorem, never a check of the rows. -/
theorem allRows_of_chunks
    (h : ∀ (b : DeficitBand) (z : Regime) (t : Fin 50), ChunkOK b z (20 * t.val) 20) : AllRowsOK := by
  intro b i z
  let t : Fin 50 := ⟨i.val / 20, by have := i.isLt; omega⟩
  let j : Fin 20 := ⟨i.val % 20, Nat.mod_lt _ (by decide)⟩
  have hs : 20 * t.val + j.val = i.val := Nat.div_add_mod i.val 20
  have hlt : 20 * t.val + j.val < 1000 := hs ▸ i.isLt
  have hEq : (⟨20 * t.val + j.val, hlt⟩ : Fin 1000) = i := Fin.ext hs
  simpa only [hEq] using h b z t j hlt

end BFAbsolute.Cert.CellArithmetic
