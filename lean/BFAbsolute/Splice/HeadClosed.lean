import BFAbsolute.Head.NumericsDeck
import BFAbsolute.Head.Nonfull
import BFAbsolute.Prefix.Drift

namespace BFAbsolute

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

/-- Reduced global proof interface. The remaining hypotheses are precisely the
external deterministic cap, the three-bin input, and the full-price six and
eight branches. No unrelated peak, drift or numerical assumption remains. -/
theorem global_upper_of_full_price_parts
    (hdet : External.DosaSgall) (hthree : External.ThreeBins)
    (hsix : ∀ I : Instance, opt I = 6 → totalPrice I (1 / 3) = 9 → ratio I ≤ (34 / 21 : ℝ))
    (height : ∀ I : Instance, opt I = 8 → totalPrice I (1 / 3) = 12 → ratio I ≤ (34 / 21 : ℝ)) :
    R ≤ (34 / 21 : ℝ) := by
  apply global_upper_of_parts hdet hthree
  · intro I hk
    rcases (totalPrice_le I (1 / 3) (by norm_num)).lt_or_eq with hp | hp
    · exact Head.nonfull_six_eight hdet I (Or.inl hk) hp
    · rw [hk] at hp
      exact hsix I hk (by norm_num at hp ⊢; exact hp)
  · intro I hk
    rcases (totalPrice_le I (1 / 3) (by norm_num)).lt_or_eq with hp | hp
    · exact Head.nonfull_six_eight hdet I (Or.inr hk) hp
    · rw [hk] at hp
      exact height I hk (by norm_num at hp ⊢; exact hp)
  · exact Head.ratio_nine_through_fourteen hdet
  · intro I
    exact clipped_drift I (p := 0) le_rfl (by norm_num) (by simpa using deficit_nonneg I)

end BFAbsolute
