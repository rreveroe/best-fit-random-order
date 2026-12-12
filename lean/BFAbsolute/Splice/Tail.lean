import BFAbsolute.Tail.Bill
import BFAbsolute.Tail.Cover

namespace BFAbsolute

open BFShared BFAbsolute.Prefix BFAbsolute.Tail

/-- Conditional tail splice. The score/weight estimates enter here only via a
fixed-scale saving envelope and the certificate at the endpoint. No value of
`Up` at one scale is used to bound it at another scale. -/
theorem up_from_149_of_parts
    (hfar : ∀ I : Instance, (17 / 1000 : ℝ) * (opt I : ℝ) ≤ deficit I →
      permMean I (clipped I (17 / 1000)) ≤ driftCost (17 / 1000))
    (hnear : ∀ I : Instance, 149 ≤ opt I → deficit I < (17 / 1000 : ℝ) * (opt I : ℝ) →
      ∃ p a e v : ℝ, 0 ≤ e ∧ 0 ≤ v ∧
        (3 / 2 - ratio I ≥ p + a / 2 - endpointCost e ((1 - 79 / 100) / 3 - a - 2 * p) v (1 / (opt I : ℝ))) ∧
        (1 / 100000 ≤ p + a / 2 - endpointCost e ((1 - 79 / 100) / 3 - a - 2 * p) v (1 / 149))) :
    ∀ k : ℕ, 149 ≤ k → Up k ≤ (149999 / 100000 : ℝ) := by
  intro k hk
  apply up_le (by omega)
  intro I hI
  have h149 : 149 ≤ opt I := by rwa [hI]
  by_cases hA : (17 / 1000 : ℝ) * (opt I : ℝ) ≤ deficit I
  · exact ratio_le_far_of_drift I h149 (hfar I hA)
  obtain ⟨p, a, e, v, he, hv, hcost, hnum⟩ := hnear I h149 (lt_of_not_ge hA)
  have hh := endpoint_to_scale he hv ((1 - 79 / 100) / 3 - a - 2 * p) (by decide : 0 < 149) h149
  linarith

end BFAbsolute
