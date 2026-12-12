import BFAbsolute.Rank78.Clock
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BFAbsolute.Rank78

open scoped BigOperators

/-- An error of the form `C / m` can be removed while using only multiples
of the rational certificate grid denominator. Here `C` is fixed *after*
fixing the instance (and the added finite set of virtual labels). -/
theorem le_of_mesh_errors {a b C : ℝ} {G : ℕ} (hG : 0 < G) (hC : 0 ≤ C)
    (h : ∀ q : ℕ, 0 < q → a ≤ b + C / (G * q : ℕ)) : a ≤ b := by
  by_contra! hn
  have hp : 0 < a - b := sub_pos.mpr hn
  obtain ⟨q, hq⟩ := exists_nat_gt (C / (a - b) + 1)
  have hqpos : (0 : ℝ) < q := by
    have h₀ : 0 ≤ C / (a - b) := div_nonneg hC hp.le
    linarith
  have hqn : 0 < q := by exact_mod_cast hqpos
  have hq' : C / (a - b) < q := by linarith
  have hqmul : C < (q : ℝ) * (a - b) := (div_lt_iff₀ hp).mp hq'
  have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hfrac : C / ((G * q : ℕ) : ℝ) < a - b := by
    have hden : (0 : ℝ) < ((G * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hG hqn
    apply (div_lt_iff₀ hden).mpr
    have hscale : (q : ℝ) ≤ ((G * q : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_left hqpos.le hG'
    calc
      C < (q : ℝ) * (a - b) := hqmul
      _ ≤ (a - b) * ((G * q : ℕ) : ℝ) := by
        rw [mul_comm (q : ℝ)]
        exact mul_le_mul_of_nonneg_left hscale hp.le
  linarith only [h q hqn, hfrac]

/-- The bad clock outcomes are charged unconditionally. The lemmas controlling
`g` can still use the entire product measure, so no conditional independence
on a collision-free sample is needed. -/
theorem clock_mean_le_with_collision {n m : ℕ} (hm : 0 < m)
    (f g : ClockSample n m → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ x, (¬ ∃ i j, i < j ∧ x.1 i = x.1 j) → f x ≤ g x)
    (hbad : ∀ x, (∃ i j, i < j ∧ x.1 i = x.1 j) → f x ≤ g x + C) :
    finiteMean f ≤ finiteMean g + C * ((clockPairs n).card : ℝ) / (m : ℝ) := by
  classical
  let B (x : ClockSample n m) : ℝ := if ∃ i j, i < j ∧ x.1 i = x.1 j then 1 else 0
  have hpoint (x : ClockSample n m) : f x ≤ g x + C * B x := by
    unfold B
    split_ifs with he
    · rw [mul_one]
      exact hbad x he
    · rw [mul_zero, add_zero]
      exact hgood x he
  have hmono : finiteMean f ≤ finiteMean (fun x => g x + C * B x) := by
    unfold finiteMean
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpoint x) (Nat.cast_nonneg _)
  have hlin : finiteMean (fun x => g x + C * B x) = finiteMean g + C * finiteMean B := by
    simp only [finiteMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  rw [hlin] at hmono
  have hB : finiteMean B ≤ ((clockPairs n).card : ℝ) / (m : ℝ) := clockCollision_le hm
  rw [mul_div_assoc]
  exact hmono.trans (add_le_add_left (mul_le_mul_of_nonneg_left hB hC) _)

end BFAbsolute.Rank78
