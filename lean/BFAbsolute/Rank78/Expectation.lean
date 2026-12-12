import BFAbsolute.Rank78.LastCut

namespace BFAbsolute.Rank78

open BFShared

noncomputable section

/-- Linearity operates on the same uniform labelled order each time. -/
theorem mean_add (I : Instance) (f g : Order I → ℝ) :
    permMean I (fun π => f π + g π) = permMean I f + permMean I g := by
  classical
  simp only [permMean, Finset.sum_add_distrib, add_div]

theorem mean_sub (I : Instance) (f g : Order I → ℝ) :
    permMean I (fun π => f π - g π) = permMean I f - permMean I g := by
  classical
  simp only [permMean, Finset.sum_sub_distrib, sub_div]

theorem mean_mul (I : Instance) (c : ℝ) (f : Order I → ℝ) :
    permMean I (fun π => c * f π) = c * permMean I f := by
  classical
  simp only [permMean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_Z (I : Instance) :
    permMean I (fun π => (Z I π : ℝ)) = 6 * expectedBins I - 9 * (opt I : ℝ) := by
  simp only [Z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, mean_sub,
    mean_mul, permMean_const, expectedBins]

/-- Expectation interface for (J). The three input estimates need not come
from the same auxiliary coupling. Neither selection nor cut time is used as
a conditioning event. -/
theorem mean_Z_of_gate (I : Instance) (N : Order I → Finset (Label I)) (T : Order I → Fin I.n → ℝ)
    (start : Order I → ℕ) (hN : ∀ π, MarkedSet I (N π))
    (hEarly : ∀ π t, t < start π → arrivals I π (N π) t = ∅)
    (hT : ∀ π (j : Fin I.n), π j ∈ N π → Cut.preLoad I π j ≤ 1 / 2 →
      X I π (j.val + 1) + otherDeficit I π j ≤ T π j)
    {p l s : ℝ}
    (hp : permMean I (earlyPeak I) ≤ p)
    (hl : permMean I (fun π => latePeak I π (N π) (start π)) ≤ l)
    (hs : s ≤ permMean I (fun π => ((retained I π (N π) (T π)).card : ℝ))) :
    permMean I (fun π => (Z I π : ℝ)) ≤ 6 - 3 * D I + p + l - 3 * s := by
  have h := permMean_mono I (fun π => gate_bound I π (N π) (T π) (start π) (hN π) (hEarly π) (hT π))
  simp only [mean_sub, mean_add, mean_mul, permMean_const] at h
  linarith only [h, hp, hl, hs]

/-- Convert a six-box expectation saving on one actual input into the
stronger frozen-for-this-extension rational ratio. -/
theorem ratio_le_of_mean_Z (I : Instance)
    (h : permMean I (fun π => (Z I π : ℝ)) ≤ -6 * (opt I : ℝ) / 20000) :
    ratio I ≤ (29999 / 20000 : ℝ) := by
  rw [mean_Z] at h
  have hpos : (0 : ℝ) < opt I := by exact_mod_cast (opt_spec I).1
  unfold ratio
  apply (div_le_iff₀ hpos).2
  linarith only [h]

end

end BFAbsolute.Rank78
