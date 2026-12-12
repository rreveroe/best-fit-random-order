import BFAsymptotic.ConditionalAverage
import BFAsymptotic.TypeMode
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

namespace BFAsymptotic

/-- The lifts of the reference word are exactly independent permutations of
its label classes. This counts all labels, even when sizes are equal. -/
private def reference_lifts_equiv {P A : Type*} (s : P → A) :
    LabelLifts s s ≃ (∀ a : A, Equiv.Perm {i // s i = a}) where
  toFun π a := {
    toFun := fun i => ⟨π.val i.val, (π.property i.val).trans i.property⟩
    invFun := fun i => ⟨π.val.symm i.val, by
      rw [← π.property (π.val.symm i.val), π.val.apply_symm_apply]
      exact i.property⟩
    left_inv := fun i => Subtype.ext (π.val.symm_apply_apply i.val)
    right_inv := fun i => Subtype.ext (π.val.apply_symm_apply i.val) }
  invFun f := ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩
  left_inv π := by
    apply Subtype.ext
    ext i
    rfl
  right_inv f := by
    funext a
    ext i
    have he : (⟨s i.val, ⟨i.val, rfl⟩⟩ : Σ a, {j // s j = a}) = ⟨a,i⟩ :=
      Sigma.subtype_ext i.property rfl
    exact congrArg (fun t : Σ a, {j // s j = a} => (f t.1 t.2).val) he

/-- L4-FAC: exact factorial count of label lifts of any word of the same type. -/
theorem label_fiber_card_factorials {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]
    (s : P → A) (w : TypeWords s) :
    Nat.card (LabelLifts s w.val) = ∏ a, (Fintype.card {i // s i = a}).factorial := by
  classical
  rw [Nat.card_eq_fintype_card]
  obtain ⟨e⟩ := (label_fiber_equinumerous s w.val w.property).2
  rw [← Fintype.card_congr e, Fintype.card_congr (reference_lifts_equiv s), Fintype.card_pi]
  simp only [Fintype.card_perm]

/-- L4-TYPECARD: number of type words times their common number of labelled
lifts equals the total number of label permutations. -/
theorem type_word_count_mul_factorials {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]
    (s : P → A) : Nat.card (TypeWords s) * (∏ a, (Fintype.card {i // s i = a}).factorial) =
      (Fintype.card P).factorial := by
  classical
  let p := permutationTypeWord s
  have card_fiber (w : TypeWords s) : Fintype.card {π : Equiv.Perm P // p π = w} =
      ∏ a, (Fintype.card {i // s i = a}).factorial := by
    rw [Fintype.card_congr (typeWordLiftEquiv s w), ← Nat.card_eq_fintype_card]
    exact label_fiber_card_factorials s w
  calc
    _ = ∑ _ : TypeWords s, ∏ a, (Fintype.card {i // s i = a}).factorial := by
      rw [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = ∑ w : TypeWords s, Fintype.card {π : Equiv.Perm P // p π = w} :=
      Finset.sum_congr rfl (fun w _ => (card_fiber w).symm)
    _ = Fintype.card (Σ w : TypeWords s, {π : Equiv.Perm P // p π = w}) := Fintype.card_sigma.symm
    _ = Fintype.card (Equiv.Perm P) := Fintype.card_congr (Equiv.sigmaFiberEquiv p)
    _ = _ := Fintype.card_perm

/-- The product probability of the exact count type of a reference word. -/
noncomputable def typeMass {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]
    (q : A → ℝ) (s : P → A) : ℝ := by
  classical
  exact ∑ w : TypeWords s, wordWeight q w.val

/-- L4-MASSFORM: count all label lifts, then all words of that type, to get
an exact product-law mass. No assumption on integer means is needed. -/
theorem type_mass_factorial_formula {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]
    (q : A → ℝ) (s : P → A) :
    typeMass q s = ((Fintype.card P).factorial : ℝ) *
      ∏ a, q a ^ (Fintype.card {i // s i = a}) / ((Fintype.card {i // s i = a}).factorial : ℝ) := by
  classical
  let c (a : A) := Fintype.card {i // s i = a}
  have hw : wordWeight q s = ∏ a, q a ^ c a := by
    unfold wordWeight
    rw [← Finset.prod_fiberwise Finset.univ s (fun j => q (s j))]
    apply Finset.prod_congr rfl
    intro a _
    calc
      (∏ i with s i = a, q (s i)) = ∏ i with s i = a, q a :=
        Finset.prod_congr rfl (fun i hi => congrArg q (Finset.mem_filter.mp hi).2)
      _ = _ := by rw [Finset.prod_const, ← Fintype.card_subtype]
  let fac : ℝ := ∏ a, ((c a).factorial : ℝ)
  have hf : fac ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => by exact_mod_cast Nat.factorial_ne_zero (c a))
  have hcard : (Fintype.card (TypeWords s) : ℝ) * fac = ((Fintype.card P).factorial : ℝ) := by
    have h := type_word_count_mul_factorials s
    rw [Nat.card_eq_fintype_card] at h
    dsimp only [fac]
    exact_mod_cast h
  unfold typeMass
  calc
    _ = ∑ _ : TypeWords s, wordWeight q s :=
      Finset.sum_congr rfl (fun w _ => word_weight_of_type_eq q s w.val w.property)
    _ = (Fintype.card (TypeWords s) : ℝ) * (∏ a, q a ^ c a) := by
      rw [Finset.sum_const, nsmul_eq_mul, hw]; rfl
    _ = _ := by
      change _ = ((Fintype.card P).factorial : ℝ) * (∏ a, q a ^ c a / ((c a).factorial : ℝ))
      rw [Finset.prod_div_distrib, ← hcard]
      change _ = (Fintype.card (TypeWords s) : ℝ) * fac * ((∏ a, q a ^ c a) / fac)
      rw [mul_assoc, ← mul_div_assoc, mul_comm fac, mul_div_cancel_right₀ _ hf]

/-- L4-MODE: the exact integer-mean type maximizes actual iid type-event mass. -/
theorem type_mass_integer_mean_is_mode {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]
    (s w : P → A) (q : A → ℝ)
    (hq : ∀ a, q a = (Fintype.card {i // s i = a} : ℝ) / (Fintype.card P : ℝ)) :
    typeMass q w ≤ typeMass q s := by
  classical
  have hsum (f : P → A) : ∑ a, Fintype.card {i // f i = a} = Fintype.card P :=
    Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv f))
  rw [type_mass_factorial_formula, type_mass_factorial_formula]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp_rw [hq]
  exact fixed_total_factorial_mode Finset.univ (fun a => Fintype.card {i // s i = a})
    (fun a => Fintype.card {i // w i = a}) (Fintype.card P) (hsum w) (hsum s)

end BFAsymptotic
