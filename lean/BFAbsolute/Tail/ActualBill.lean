import BFAbsolute.Tail.GuardedBound
import BFAbsolute.Tail.NoGuard
import BFAbsolute.Tail.ScoreScale

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix

/-- The two price/volume alternatives now refer to the same original BF run,
and the nonnegative score credit may be less than the actual suffix optimum. -/
theorem NearCell.actual_bill {I : Instance} (e : NearCell I) (Z : Order I → ℝ)
    (hZ : ∀ π : Order I, Z π ≤ (e.suffixScore π : ℝ)) (π : Order I) :
    let G := guardedCost (opt I : ℝ) e.band.pay (clipped I e.band.pay π) (Z π)
    let U := volumeCost (opt I : ℝ) (e.suffixWeight π)
    (bins I π : ℝ) ≤ G + max (U - G) 0 :=
  branch_max I (e.HasGuard) e.band.pay (clipped I e.band.pay) (fun π => e.suffixScore π) Z e.suffixWeight
    (fun π h => e.guarded_bound π h) (fun π h => e.volume_bound π h) hZ π

theorem NearCell.scaled_actual_bill {I : Instance} (e : NearCell I) {a : ℝ}
    (ha : 0 ≤ a) (h : a * (opt I : ℝ) ≤ e.meanScore) (π : Order I) :
    let G := guardedCost (opt I : ℝ) e.band.pay (clipped I e.band.pay π) (e.scaledScore a π)
    let U := volumeCost (opt I : ℝ) (e.suffixWeight π)
    (bins I π : ℝ) ≤ G + max (U - G) 0 :=
  e.actual_bill (e.scaledScore a) (fun π => (e.scaledScore_bounds ha h π).2) π

end BFAbsolute.Tail
