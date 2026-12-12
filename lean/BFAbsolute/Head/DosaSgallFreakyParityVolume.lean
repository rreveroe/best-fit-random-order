import BFAbsolute.Head.DosaSgall

namespace BFAbsolute.DosaSgall

/-- Source E.2/Case 3 volume contradiction when parity is injective on the
later regular 2-items. The single displayed pair is the actual G/F pair;
`rest` excludes those two bins. -/
theorem freaky_before_two_volume (b k common big : ℕ) (Δ B H pair rest V : ℝ)
    (hK : 3 ≤ k) (hΔ : 0 ≤ Δ) (hCount : b = common + k + big)
    (hResidue : (b : ℝ) = (17 / 10 : ℝ) * k + 1 / 10)
    (hγ : (common : ℝ) ≤ (k : ℝ) / 2 + 3 / 2)
    (hBig : (5 / 6 : ℝ) * big ≤ B)
    (hH : (k : ℝ) / 2 + ((k : ℝ) - 2) * Δ ≤ H)
    (hPair : (3 / 2 : ℝ) - Δ < pair)
    (hRest : (2 / 3 : ℝ) * ((common : ℝ) - 2) ≤ rest)
    (hV : B + H + pair + rest ≤ V) (hOpt : V ≤ k) : False := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hK
  have hGain : Δ ≤ ((k : ℝ) - 2) * Δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) - 2 by linarith only [hk']) hΔ
  have hCount' : (b : ℝ) = (common : ℝ) + k + big := by exact_mod_cast hCount
  linarith only [hGain, hCount', hResidue, hγ, hBig, hH, hPair, hRest, hV, hOpt]

/-- Even allowing one parity collision, a collision in a later 2-bin
suffices if its predecessor can be chosen disjoint from the freaky pair.
The two pair estimates are for disjoint common-bin sets; therefore this
lemma cannot be used to count G or F twice. Only the earliest possible
collision is left by this volume repair. -/
theorem freaky_before_two_volume_of_disjoint_collision (b k common big : ℕ)
    (Δ B H GF PB rest V : ℝ)
    (hK : 4 ≤ k) (hΔ : 0 ≤ Δ) (hCount : b = common + k + big)
    (hResidue : (b : ℝ) = (17 / 10 : ℝ) * k + 1 / 10)
    (hγ : (common : ℝ) ≤ (k : ℝ) / 2 + 5 / 2)
    (hBig : (5 / 6 : ℝ) * big ≤ B)
    (hH : (k : ℝ) / 2 + ((k : ℝ) - 2) * Δ ≤ H)
    (hGF : (3 / 2 : ℝ) - Δ < GF) (hPB : (3 / 2 : ℝ) - Δ < PB)
    (hRest : (2 / 3 : ℝ) * ((common : ℝ) - 4) ≤ rest)
    (hV : B + H + GF + PB + rest ≤ V) (hOpt : V ≤ k) : False := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hK
  have hGain : 2 * Δ ≤ ((k : ℝ) - 2) * Δ :=
    mul_le_mul_of_nonneg_right (by linarith only [hk']) hΔ
  have hCount' : (b : ℝ) = (common : ℝ) + k + big := by exact_mod_cast hCount
  linarith only [hGain, hCount', hResidue, hγ, hBig, hH, hGF, hPB, hRest, hV, hOpt]

end BFAbsolute.DosaSgall
