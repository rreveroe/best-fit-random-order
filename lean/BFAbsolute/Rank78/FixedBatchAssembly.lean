import BFAbsolute.Rank78.FixedBatchMain
import BFAbsolute.Rank78.FixedBatchPeakGrouping
import BFAbsolute.Rank78.FixedBatchCertificateInterface

/-! The prospective release interface; this file imports no concrete
certificate block. Two verified sums and two integer comparisons suffice. -/
namespace BFAbsolute.Rank78.FixedBatch
open BFShared BFAbsolute.Head

/-- Complete layer theorem with only the two fixed comparison means as
remaining numerical premises. No monotonicity of `Up` is assumed. -/
theorem up_from_78_of_two_peaks
    (hSmall : peakFunctional id (fixedBatchSmall 177 0) ≤ 801 / 25)
    (hHigh : peakFunctional id (fixedBatchHigh 176) ≤ 26)
    (k : ℕ) (hk : 78 ≤ k) : Up k ≤ (29999 / 20000 : ℝ) := by
  apply up_le (show 0 < k by omega)
  intro I hI
  exact ratio_from_78_of_two_peaks I (hI.symm ▸ hk) hSmall hHigh

/-- Proof-only final synthesis. The integer comparisons do not reduce a
single arithmetic block when the two `RangeSum` witnesses are supplied. -/
theorem up_from_78_of_integer_tables {small high : ℕ}
    (hs : RangeSum smallTable 1 177 small) (hh : RangeSum highTable 1 176 high)
    (hSmall : 25*small ≤ 801*Nat.factorial 177) (hHigh : high ≤ 26*Nat.factorial 176)
    (k : ℕ) (hk : 78 ≤ k) : Up k ≤ (29999 / 20000 : ℝ) := by
  have hs0 : (0 : ℝ) < Nat.factorial 177 := by exact_mod_cast Nat.factorial_pos 177
  have hh0 : (0 : ℝ) < Nat.factorial 176 := by exact_mod_cast Nat.factorial_pos 176
  have hs' : 25*(small:ℝ) ≤ 801*(Nat.factorial 177:ℝ) := by exact_mod_cast hSmall
  have hh' : (high:ℝ) ≤ 26*(Nat.factorial 176:ℝ) := by exact_mod_cast hHigh
  apply up_from_78_of_two_peaks _ _ k hk
  · rw [fixedBatchSmall_peak_eq_numerator, hs.numerator_eq]
    exact (div_le_iff₀ hs0).2 (by linarith only [hs'])
  · rw [fixedBatchHigh_peak_eq_numerator, hh.numerator_eq]
    exact (div_le_iff₀ hh0).2 hh'

end BFAbsolute.Rank78.FixedBatch
