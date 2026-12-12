import BFAsymptotic.WeakOrderPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BFAsymptotic
open Polynomial

/-- Mixing the weak-order classes and the coarse type words does not
increase the inverse-tier degree. Terms with no outer arrivals are
constants, including the case of a zero-length horizon. -/
theorem weak_order_mixture_polynomial {ι : Type*} (S : Finset ι) (n : ℕ)
    (outer distinct : ι → ℕ) (val : ι → ℚ)
    (h : ∀ i ∈ S, distinct i ≤ outer i ∧ outer i ≤ n ∧ (outer i ≠ 0 → 0 < distinct i)) :
    ∃ P : ℚ[X], P.natDegree ≤ n-1 ∧ ∀ k : ℕ, 0 < k →
      P.eval (1/(k:ℚ)) = ∑ i ∈ S, val i * ((k.choose (distinct i) : ℚ) / (k:ℚ)^(outer i)) := by
  classical
  have hi (i : S) : ∃ P : ℚ[X], P.natDegree ≤ n-1 ∧ ∀ k : ℕ, 0 < k →
      P.eval (1/(k:ℚ)) = val i * ((k.choose (distinct i) : ℚ) / (k:ℚ)^(outer i)) := by
    obtain ⟨hjo, hon, hjpos⟩ := h i i.property
    by_cases h0 : outer i = 0
    · have hj : distinct i = 0 := by omega
      exact ⟨C (val i), by simp,fun k _ => by simp [h0,hj]⟩
    · obtain ⟨P,hP,he⟩ := weak_order_weight_polynomial (outer i) (distinct i) (hjpos h0) hjo
      refine ⟨C (val i)*P, ?_,fun k hk => by rw [eval_mul,eval_C,he k hk]⟩
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add]
      omega
  choose P hdeg heval using hi
  let b : ℕ := n-1
  have hsum (T : Finset S) : (∑ i ∈ T, P i).natDegree ≤ b := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hm ih =>
      rw [Finset.sum_insert hm]
      exact (natDegree_add_le _ _).trans (max_le (hdeg i) ih)
  refine ⟨∑ i : S, P i, hsum _, fun k hk => ?_⟩
  have he (T : Finset S) : (∑ i ∈ T, P i).eval (1/(k:ℚ)) = ∑ i ∈ T, (P i).eval (1/(k:ℚ)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T h ih => rw [Finset.sum_insert h,Finset.sum_insert h,eval_add,ih]
  rw [he]
  simp_rw [heval _ k hk]
  exact Finset.sum_coe_sort S (fun i => val i * ((k.choose (distinct i) : ℚ) / (k:ℚ)^(outer i)))

end BFAsymptotic
