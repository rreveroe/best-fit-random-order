import BFShared.Opt
import Mathlib.Data.Fintype.Perm

/-! Uniform finite expectations are over label permutations, not distinct size words. -/

namespace BFShared

noncomputable section

def permMean (I : Instance) (f : Order I → ℝ) : ℝ := by
  classical
  exact (∑ π, f π) / (Fintype.card (Order I) : ℝ)

def expectedBins (I : Instance) : ℝ := permMean I (fun π => (bins I π : ℝ))

def ratio (I : Instance) : ℝ := expectedBins I / (opt I : ℝ)

theorem perm_card (I : Instance) : Fintype.card (Order I) = I.n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

theorem perm_card_pos (I : Instance) : 0 < (Fintype.card (Order I) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Order I)

theorem permMean_const (I : Instance) (c : ℝ) : permMean I (fun _ => c) = c := by
  classical
  simp [permMean, (perm_card_pos I).ne', mul_comm]

theorem permMean_mono (I : Instance) {f g : Order I → ℝ}
    (h : ∀ π, f π ≤ g π) : permMean I f ≤ permMean I g := by
  classical
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => h π) (perm_card_pos I).le

theorem permMean_le (I : Instance) (f : Order I → ℝ) (c : ℝ) (h : ∀ π, f π ≤ c) :
    permMean I f ≤ c := by
  rw [← permMean_const I c]
  exact permMean_mono I h

theorem le_permMean (I : Instance) (f : Order I → ℝ) (c : ℝ) (h : ∀ π, c ≤ f π) :
    c ≤ permMean I f := by
  rw [← permMean_const I c]
  exact permMean_mono I h

end

end BFShared
