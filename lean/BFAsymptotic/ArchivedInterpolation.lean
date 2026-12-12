import BFAsymptotic.ArchivedArithmetic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BFAsymptotic.ArchivedArithmetic
open Polynomial Finset

/-- Test the archived linear functional on an exact rational monomial.
This avoids introducing a new interpolation or polynomial-root dependency. -/
def node (i : ℕ) : ℚ := 1/((i+1 : ℕ) : ℚ)

def moment (d : ℕ) : ℚ := ((List.range 22).map fun i => weight i*(node i)^d).sum

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

private theorem monomial_0 : moment 0 = (1/256 : ℚ)^0 := by decide +kernel
private theorem monomial_1 : moment 1 = (1/256 : ℚ)^1 := by decide +kernel
private theorem monomial_2 : moment 2 = (1/256 : ℚ)^2 := by decide +kernel
private theorem monomial_3 : moment 3 = (1/256 : ℚ)^3 := by decide +kernel
private theorem monomial_4 : moment 4 = (1/256 : ℚ)^4 := by decide +kernel
private theorem monomial_5 : moment 5 = (1/256 : ℚ)^5 := by decide +kernel
private theorem monomial_6 : moment 6 = (1/256 : ℚ)^6 := by decide +kernel
private theorem monomial_7 : moment 7 = (1/256 : ℚ)^7 := by decide +kernel
private theorem monomial_8 : moment 8 = (1/256 : ℚ)^8 := by decide +kernel
private theorem monomial_9 : moment 9 = (1/256 : ℚ)^9 := by decide +kernel
private theorem monomial_10 : moment 10 = (1/256 : ℚ)^10 := by decide +kernel
private theorem monomial_11 : moment 11 = (1/256 : ℚ)^11 := by decide +kernel
private theorem monomial_12 : moment 12 = (1/256 : ℚ)^12 := by decide +kernel
private theorem monomial_13 : moment 13 = (1/256 : ℚ)^13 := by decide +kernel
private theorem monomial_14 : moment 14 = (1/256 : ℚ)^14 := by decide +kernel
private theorem monomial_15 : moment 15 = (1/256 : ℚ)^15 := by decide +kernel
private theorem monomial_16 : moment 16 = (1/256 : ℚ)^16 := by decide +kernel
private theorem monomial_17 : moment 17 = (1/256 : ℚ)^17 := by decide +kernel
private theorem monomial_18 : moment 18 = (1/256 : ℚ)^18 := by decide +kernel
private theorem monomial_19 : moment 19 = (1/256 : ℚ)^19 := by decide +kernel
private theorem monomial_20 : moment 20 = (1/256 : ℚ)^20 := by decide +kernel
private theorem monomial_21 : moment 21 = (1/256 : ℚ)^21 := by decide +kernel

private theorem moment_eq (d : ℕ) (hd : d < 22) : moment d = (1/256 : ℚ)^d := by
  have he : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact monomial_0
  · exact monomial_1
  · exact monomial_2
  · exact monomial_3
  · exact monomial_4
  · exact monomial_5
  · exact monomial_6
  · exact monomial_7
  · exact monomial_8
  · exact monomial_9
  · exact monomial_10
  · exact monomial_11
  · exact monomial_12
  · exact monomial_13
  · exact monomial_14
  · exact monomial_15
  · exact monomial_16
  · exact monomial_17
  · exact monomial_18
  · exact monomial_19
  · exact monomial_20
  · exact monomial_21

private theorem list_sum_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

/-- By linearity on the monomial basis, the archived weights evaluate
any degree-at-most-21 polynomial at the target inverse tier count. -/
theorem weight_eval (P : ℚ[X]) (hP : P.natDegree ≤ 21) :
    P.eval (1/256) = ((List.range 22).map fun i => weight i*P.eval (node i)).sum := by
  rw [list_sum_range]
  have h : P.natDegree < 22 := Nat.lt_succ_of_le hP
  simp_rw [eval_eq_sum_range' h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hm := moment_eq d (Finset.mem_range.mp hd)
  unfold moment at hm
  rw [list_sum_range] at hm
  rw [← hm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end BFAsymptotic.ArchivedArithmetic
