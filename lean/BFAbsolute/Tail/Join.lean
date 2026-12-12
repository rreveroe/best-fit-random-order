import BFShared
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Tail

open BFShared

/-- The guarded ledger written with any credit score that is bounded by the real score. -/
noncomputable def guardedCost (k p d y : ℝ) : ℝ := (3 / 2 - p) * k + 3 / 2 + d - y / 2

noncomputable def volumeCost (k w : ℝ) : ℝ := 4 / 3 * k + 1 + w / 6

/-- ABS-T-JOIN: a pointwise branch estimate; it does not condition a mean on the guard. -/
theorem branch_max (I : Instance) (guard : Order I → Prop) (p : ℝ)
    (d y z w : Order I → ℝ)
    (hguard : ∀ π, guard π → (bins I π : ℝ) ≤ guardedCost (opt I : ℝ) p (d π) (y π))
    (hvol : ∀ π, ¬guard π → (bins I π : ℝ) ≤ volumeCost (opt I : ℝ) (w π))
    (hcredit : ∀ π, z π ≤ y π) (π : Order I) :
    let G := guardedCost (opt I : ℝ) p (d π) (z π)
    let U := volumeCost (opt I : ℝ) (w π)
    (bins I π : ℝ) ≤ G + max (U - G) 0 := by
  dsimp only
  generalize hg : guardedCost (opt I : ℝ) p (d π) (z π) = G
  generalize hu : volumeCost (opt I : ℝ) (w π) = U
  by_cases h : guard π
  · have hb := hguard π h
    have hz := hcredit π
    unfold guardedCost at hb hg
    have hG : (bins I π : ℝ) ≤ G := by linarith
    exact hG.trans (le_add_of_nonneg_right (le_max_right _ _))
  · have hU := hvol π h
    rw [hu] at hU
    have hdiff : U - G ≤ max (U - G) 0 := le_max_left _ _
    linarith

end BFAbsolute.Tail
