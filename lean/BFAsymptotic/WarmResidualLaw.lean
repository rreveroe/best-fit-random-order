import BFAsymptotic.WarmNoReplacement
import Mathlib.Logic.Equiv.Fin.Basic

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

private def leftPos (k r : ℕ) (j : Fin k) : Fin (k+r) := finSumFinEquiv (.inl j)
private def rightPos (k r : ℕ) (j : Fin r) : Fin (k+r) := finSumFinEquiv (.inr j)

abbrev Unseen {k r : ℕ} (w : Good (k+r) k) := {a : Fin (k+r) // a ∉ Set.range w.val}
abbrev FixedPrefix {k r : ℕ} (w : Good (k+r) k) :=
  {π : Equiv.Perm (Fin (k+r)) // ∀ j : Fin k, π (leftPos k r j) = w.val j}

private theorem split_ne (k r : ℕ) (i : Fin k) (j : Fin r) : leftPos k r i ≠ rightPos k r j := by
  intro h
  exact Sum.noConfusion (finSumFinEquiv.injective h)

private def rightOfFixed {k r : ℕ} (w : Good (k+r) k) (π : FixedPrefix w) (j : Fin r) : Unseen w :=
  ⟨π.val (rightPos k r j), fun ⟨i,hi⟩ => split_ne k r i j (π.val.injective ((π.property i).trans hi))⟩

private theorem rightOfFixed_bijective {k r : ℕ} (w : Good (k+r) k) (π : FixedPrefix w) :
    Function.Bijective (rightOfFixed w π) := by
  refine ⟨fun i j hh => ?_,fun y => ?_⟩
  · have he := π.val.injective (congrArg Subtype.val hh)
    exact Sum.inr.inj (finSumFinEquiv.injective he)
  · obtain ⟨x,hx⟩ := π.val.surjective y.val
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective x
    cases p with
    | inl j => exact (y.property ⟨j,(π.property j).symm.trans hx⟩).elim
    | inr j => exact ⟨j,Subtype.ext hx⟩

private def complete {k r : ℕ} (w : Good (k+r) k) (tail : Fin r ≃ Unseen w) : FixedPrefix w := by
  let e : Fin k ↪ Fin (k+r) := ⟨w.val,w.property⟩
  let out := (Equiv.sumCongr e.toEquivRange tail).trans (Equiv.sumCompl (fun a => a ∈ Set.range w.val))
  refine ⟨finSumFinEquiv.symm.trans out,fun j => ?_⟩
  simp [out,leftPos,e,Equiv.sumCompl_apply_inl]
  rfl

@[simp] private theorem complete_right {k r : ℕ} (w : Good (k+r) k) (tail : Fin r ≃ Unseen w)
    (j : Fin r) : (complete w tail).val (rightPos k r j) = (tail j).val := by
  simp [complete,rightPos,Equiv.sumCompl_apply_inr]

/-- The permutations in the fiber of a fixed revealed prefix are in
bijection with all orders of the unseen labels. No success event enters
this fiber. The complement is determined only by the revealed labels. -/
def fixed_prefix_residual_equiv {k r : ℕ} (w : Good (k+r) k) : FixedPrefix w ≃ (Fin r ≃ Unseen w) where
  toFun π := Equiv.ofBijective (rightOfFixed w π) (rightOfFixed_bijective w π)
  invFun := complete w
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective i
    cases p with
    | inl j => exact ((complete w _).property j).trans (π.property j).symm
    | inr j => exact complete_right w _ j
  right_inv tail := by
    apply Equiv.ext
    intro j
    exact Subtype.ext (complete_right w tail j)

/-- The exact finite conditional law suitable for a calendar block:
after specifying the full revealed label prefix, the suffix is uniform
on the unseen label orders. -/
theorem mean_fixed_prefix_suffix {k r : ℕ} (w : Good (k+r) k) (f : (Fin r → Fin (k+r)) → ℝ) :
    mean (fun π : FixedPrefix w => f (fun j => π.val (rightPos k r j))) =
      mean (fun tail : Fin r ≃ Unseen w => f (fun j => (tail j).val)) := by
  let e := fixed_prefix_residual_equiv w
  unfold mean
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp (fun tail => f (fun j => (tail j).val))

end
end BFAsymptotic.WarmSampling
