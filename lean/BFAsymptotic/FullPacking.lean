import BFShared.Opt
import Mathlib.Tactic.Ring

namespace BFAsymptotic
open BFShared

/-- L2-FULL: a displayed exact-fill assignment attains the volume lower bound. -/
theorem opt_eq_of_exact_fill (I : Instance) (b : ℕ) (f : Label I → Fin b)
    (h : ∀ j, rowLoad I f j = 1) : opt I = b := by
  have hv : volume I = (b : ℝ) := by
    rw [← sum_rowLoad I f]
    simp [h]
  refine le_antisymm ((opt_spec I).2.2 b ⟨f, fun j => (h j).le⟩) ?_
  have hh := volume_le_opt I
  rw [hv] at hh
  exact_mod_cast hh

/-- L2-ARITH: the two per-box numerator identities, before normalization. -/
theorem exact_fill_template_numerators (Q x t : ℤ) :
    (Q + 3*t) + 3*(Q - t) = 4*Q ∧ (2*Q - 2*x) + 2*(Q + x) = 4*Q := by
  constructor <;> ring

end BFAsymptotic
