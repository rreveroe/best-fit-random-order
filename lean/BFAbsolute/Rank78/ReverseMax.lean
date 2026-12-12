import BFAbsolute.Rank78.FiniteMax
import BFAbsolute.Rank78.ReverseClock
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Rank78

noncomputable section

theorem clockWeightedPrefix_reveal_invariant {n m s : ℕ} (w : Fin n → ℝ) (x y : Fin n → Fin m)
    (h : clockReveal s y = clockReveal s x) : clockWeightedPrefix w y s = clockWeightedPrefix w x s := by
  unfold clockWeightedPrefix
  apply Finset.sum_congr rfl
  intro i _
  have hh := (clockReveal_eq_iff s x y).mp h i
  by_cases hi : (x i).val < s
  · simp only [if_pos hi] at hh
    rw [if_pos hh, if_pos hi]
  · simp only [if_neg hi] at hh
    rw [hh]

private theorem finiteMean_mono' {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ x, f x ≤ g x) : finiteMean f ≤ finiteMean g := by
  unfold finiteMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem finiteMean_add_const {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (c : ℝ) : finiteMean (fun x => f x+c) = finiteMean f+c := by
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  unfold finiteMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, add_div]
  rw [mul_div_cancel_left₀ c hcard.ne']

/-- First-hit bound for the shifted reverse clock on aligned cutoffs.
The event is about the maximum of an auxiliary path, not the actual BF cut. -/
theorem reverse_hinge_tail {n m l r : ℕ} (hl : 0 < l) (hlr : l ≤ r) (hrm : r ≤ m)
    (w : Fin n → ℝ) (L u d : ℝ) :
    d * finiteMean (finiteIndicator (fun x : Fin n → Fin m => ∃ s : Fin (r-l+1),
      u ≤ ((l : ℝ) / ((r-s.val : ℕ) : ℝ)) * clockWeightedPrefix w x (r-s.val) + L)) ≤
      finiteMean (fun x : Fin n → Fin m => max 0 (clockWeightedPrefix w x l + L - u + d)) := by
  let c (i : Fin (r-l+1)) := r - i.val
  let J (x : Fin n → Fin m) (i : Fin (r-l+1)) := ((l : ℝ) / (c i : ℝ)) * clockWeightedPrefix w x (c i) + L
  let hit (i : Fin (r-l+1)) (x : Fin n → Fin m) := u ≤ J x i
  let G (x : Fin n → Fin m) := max 0 (clockWeightedPrefix w x l + L - u + d)
  change d * finiteMean (finiteIndicator (fun x => ∃ i, hit i x)) ≤ finiteMean G
  have hcl (i : Fin (r-l+1)) : l ≤ c i := by have := i.isLt; dsimp [c]; omega
  have hcm (i : Fin (r-l+1)) : c i ≤ m := (Nat.sub_le _ _).trans hrm
  apply finiteMean_firstHit_tail_of_refining (stat := fun i => clockReveal (c i)) hit G d
  · intro x
    exact le_max_left _ _
  · intro i j hij x y hs
    exact clockReveal_eq_of_le (Nat.sub_le_sub_left (show i.val ≤ j.val from hij) r) hs
  · intro i x y e
    have h := clockWeightedPrefix_reveal_invariant w x y e
    change u ≤ J x i ↔ u ≤ J y i
    simp only [J, h]
  · intro i x hx
    apply finiteFiber_paid_of_mean (clockReveal (c i)) x G d
    letI : Nonempty (ClockRevealFiber x (c i)) := ⟨⟨x, rfl⟩⟩
    have hmono := finiteMean_mono' (A := ClockRevealFiber x (c i)) (f := fun y =>
      clockWeightedPrefix w y.val l + (L-u+d)) (g := fun y => G y.val) (fun y => by
        unfold G
        have he : clockWeightedPrefix w y.val l + (L-u+d) =
          clockWeightedPrefix w y.val l + L - u + d := by linarith only
        exact he.le.trans (le_max_right _ _))
    rw [finiteMean_add_const, clockReveal_weighted_mean w x (hl.trans_le (hcl i)) (hcm i) (hcl i)] at hmono
    change u ≤ ((l : ℝ) / (c i : ℝ)) * clockWeightedPrefix w x (c i) + L at hx
    exact (by linarith only [hx] : d ≤ ((l : ℝ) / (c i : ℝ)) * clockWeightedPrefix w x (c i) + (L-u+d)).trans hmono

end

end BFAbsolute.Rank78
