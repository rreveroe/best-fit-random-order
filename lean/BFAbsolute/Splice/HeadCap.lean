import BFAbsolute.Splice.HeadThree
import BFAbsolute.Head.FullSixBill
import BFAbsolute.Head.E1ProjectionRun

namespace BFAbsolute

open BFShared BFAbsolute.Cut

namespace Head

/-- The actual six-bin full-price branch with no unproved event or numerical
premise. Only the deterministic cap remains external. -/
theorem full_six_ratio (hdet : External.DosaSgall) (I : Instance)
    (hk : opt I = 6) (hp : totalPrice I (1 / 3) = 9) : ratio I ≤ (34 / 21 : ℝ) :=
  full_six_ratio_of_E1 hdet (fun J A π hJ hf hB hold hlo =>
    E1Projection.third_short_six_projected_e1 J π A hJ hf hB hold hlo) I hk hp

/-- Actual six-bin layer, combining full and non-full prices. -/
theorem six (hdet : External.DosaSgall) (I : Instance) (hk : opt I = 6) : ratio I ≤ (34 / 21 : ℝ) := by
  rcases (totalPrice_le I (1 / 3) (by norm_num)).lt_or_eq with h | h
  · exact nonfull_six_eight hdet I (Or.inl hk) h
  · rw [hk] at h
    exact full_six_ratio hdet I hk (by norm_num at h ⊢; exact h)

end Head

/-- All expectation and finite-scale obligations are now checked. The only
premise of the global splice is the frozen deterministic cap. This theorem
is not the unconditional statement `BFAbsolute.global_upper`. -/
theorem global_upper_of_cap (hdet : External.DosaSgall) : R ≤ (34 / 21 : ℝ) :=
  global_upper_of_cap_and_six_full_price hdet (Head.full_six_ratio hdet)

end BFAbsolute
