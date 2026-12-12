import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BFAsymptotic

/-- U2-MOMENT: one template of at most three slots has squared histogram
mass at most nine, uniformly in the number of types. -/
theorem template_histogram_sq_le_nine {A : Type*} (T : Finset A) (y : A → ℕ)
    (h : ∑ a ∈ T, y a ≤ 3) : ∑ a ∈ T, y a ^ 2 ≤ 9 := by
  have total : (∑ a ∈ T, y a ^ 2) ≤ 3 * ∑ a ∈ T, y a := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have ha' := (Finset.single_le_sum (f := y) (fun a _ => Nat.zero_le (y a)) ha).trans h
    rw [pow_two]
    exact Nat.mul_le_mul_right (y a) ha'
  exact total.trans (Nat.mul_le_mul_left 3 h)

/-- Per-window positive overload is paid by the count of unmatched slots
and the nonnegative difference in main budgets. No independence needed. -/
theorem template_positive_excess (D b d deficit : ℝ) (hd : 0 ≤ deficit)
    (hb : d ≤ b) (hD : D ≤ b + deficit) : max 0 (D-d) ≤ (b-d) + deficit := by
  apply max_le
  · linarith only [hd, hb]
  · linarith only [hD]

end BFAsymptotic
