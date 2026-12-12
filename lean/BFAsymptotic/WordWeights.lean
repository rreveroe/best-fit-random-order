import BFAsymptotic.LabelFiber
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace BFAsymptotic

/-- The product-law mass of a finite type word under independent arrivals. -/
noncomputable def wordWeight {P A : Type*} [Fintype P] (q : A → ℝ) (w : P → A) : ℝ :=
  ∏ j, q (w j)

/-- L4-WEIGHT: iid type words of identical multiplicities have equal mass. -/
theorem word_weight_of_type_eq {P A : Type*} [Fintype P] [DecidableEq A]
    (q : A → ℝ) (s w : P → A)
    (hc : ∀ a, Fintype.card {j // w j = a} = Fintype.card {i // s i = a}) :
    wordWeight q w = wordWeight q s := by
  obtain ⟨⟨τ, hτ⟩⟩ := (label_fiber_equinumerous s w hc).1
  simp only [wordWeight, ← hτ]
  exact τ.prod_comp Finset.univ (fun j => q (s j)) (by simp)

/-- L4-PRODUCT: conditioning the product weights on a nonempty family of
words all of the reference type gives ordinary averaging over that family.
It proves the iid side of the conditional-law identity, not a lower bound
on the probability of the family. -/
theorem product_conditioned_type_mean {P A : Type*} [Fintype P] [DecidableEq A]
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (s : P → A) (E : Finset (P → A))
    (hc : ∀ w ∈ E, ∀ a, Fintype.card {j // w j = a} = Fintype.card {i // s i = a})
    (f : (P → A) → ℝ) :
    (∑ w ∈ E, wordWeight q w * f w) / (∑ w ∈ E, wordWeight q w) =
      (∑ w ∈ E, f w) / (E.card : ℝ) := by
  classical
  let d := wordWeight q s
  have nonzero (T : Finset P) : (∏ j ∈ T, q (s j)) ≠ 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_ne_zero (hq (s a)).ne' ih
  have hd : d ≠ 0 := nonzero Finset.univ
  have h₁ : (∑ w ∈ E, wordWeight q w * f w) = d * ∑ w ∈ E, f w := by
    have distribute (T : Finset (P → A)) :
        (∑ w ∈ T, d * f w) = d * ∑ w ∈ T, f w := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih => simp only [Finset.sum_insert ha, ih, mul_add]
    rw [← distribute E]
    exact Finset.sum_congr rfl (fun w hw => congrArg (fun y => y * f w) (word_weight_of_type_eq q s w (hc w hw)))
  have h₂ : (∑ w ∈ E, wordWeight q w) = d * (E.card : ℝ) := by
    calc
      _ = ∑ _w ∈ E, d := Finset.sum_congr rfl (fun w hw => word_weight_of_type_eq q s w (hc w hw))
      _ = d * (E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h₁, h₂]
  exact mul_div_mul_left _ _ hd

end BFAsymptotic
