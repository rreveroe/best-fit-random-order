import BFAbsolute.Rank78.Base
import BFAbsolute.Prefix.Drift
import Mathlib.Algebra.BigOperators.Field

namespace BFAbsolute.Rank78.FixedBatch

open BFShared BFAbsolute.Prefix

/-- The integer deficit in the quarter-threshold inventory is twice the
actual real price deficit used by the clipped-drift theorem. -/
theorem clipped_deficit_eq (I : Instance) : deficit I = (D I : ℝ)/2 := by
  have hs : ((∑ a : Label I, units I a : ℕ) : ℝ) + (D I : ℝ) = 3*(opt I : ℝ) := by
    exact_mod_cast sum_units_add_D I
  rw [deficit, Cut.totalPrice]
  simp only [Cut.price, ← Finset.sum_div, ← Nat.cast_sum]
  change (3/2:ℝ)*(opt I : ℝ)-((∑ a : Label I, units I a : ℕ) : ℝ)/2 = _
  linarith only [hs]

/-- All large-deficit instances at every scale from 78, using only the
actual clipped-drift guarantee, not a previous published tail bound. -/
theorem ratio_far (I : Instance) (hk : 78 ≤ opt I) (hD : 2*opt I ≤ 41*D I) :
    ratio I ≤ (29999/20000 : ℝ) := by
  have hk' : (78 : ℝ) ≤ opt I := by exact_mod_cast hk
  have hD' : 2*(opt I : ℝ) ≤ 41*(D I : ℝ) := by exact_mod_cast hD
  have hbud : (1/41 : ℝ)*(opt I : ℝ) ≤ deficit I := by
    rw [clipped_deficit_eq]
    linarith only [hD']
  have hp := clipped_drift I (p := 1/41) (by norm_num) (by norm_num) hbud
  have hb := expected_le_from_clip I (1/41) (driftCost (1/41)) hp
  norm_num [driftCost] at hb
  have hpos : (0 : ℝ) < opt I := by linarith only [hk']
  apply (div_le_iff₀ hpos).2
  linarith only [hb,hk']

end BFAbsolute.Rank78.FixedBatch
