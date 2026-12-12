import BFAsymptotic.WordWeights
import BFAsymptotic.SharedWord
import BFShared.Mean
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BFAsymptotic
open BFShared
noncomputable section

/-- L4-FIBMEAN: when every outcome has the same positive number of labelled
lifts, averaging over the labels is exactly unweighted outcome averaging. -/
theorem uniform_mean_of_constant_fibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → Y) (k : ℕ) (hk : 0 < k)
    (hh : ∀ y, Fintype.card {x // p x = y} = k) (f : Y → ℝ) :
    (∑ x, f (p x)) / (Fintype.card X : ℝ) = (∑ y, f y) / (Fintype.card Y : ℝ) := by
  classical
  have weighted (v : Y → ℝ) : (∑ x, v (p x)) = (k : ℝ) * ∑ y, v y := by
    rw [← Finset.sum_fiberwise Finset.univ p (fun x => v (p x)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have hcard : (Finset.univ.filter (fun x => p x = y)).card = k := by
      rw [← Fintype.card_subtype, hh]
    calc
      (∑ x with p x = y, v (p x)) = ∑ x with p x = y, v y := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hc : (Fintype.card X : ℝ) = (k : ℝ) * (Fintype.card Y : ℝ) := by
    simpa using weighted (fun _ => 1)
  rw [weighted, hc]
  exact mul_div_mul_left _ _ (by exact_mod_cast hk.ne')

abbrev TypeWords {P A : Type*} [Fintype P] [DecidableEq A] (s : P → A) :=
  {w : P → A // ∀ a, Fintype.card {j // w j = a} = Fintype.card {i // s i = a}}

private theorem type_count_comp {P A : Type*} [Fintype P] [DecidableEq A]
    (s : P → A) (π : Equiv.Perm P) (a : A) :
    Fintype.card {j // s (π j) = a} = Fintype.card {i // s i = a} := by
  apply Fintype.card_congr
  exact {
    toFun := fun j => ⟨π j.val, j.property⟩
    invFun := fun i => ⟨π.symm i.val, by simpa using i.property⟩
    left_inv := fun j => Subtype.ext (π.symm_apply_apply j.val)
    right_inv := fun i => Subtype.ext (π.apply_symm_apply i.val)
  }

/-- Image of a permutation in the exact-composition word space. -/
def permutationTypeWord {P A : Type*} [Fintype P] [DecidableEq A]
    (s : P → A) (π : Equiv.Perm P) : TypeWords s :=
  ⟨fun j => s (π j), type_count_comp s π⟩

/-- The projection fiber is the type-word lift predicate. -/
def typeWordLiftEquiv {P A : Type*} [Fintype P] [DecidableEq A]
    (s : P → A) (w : TypeWords s) :
    {π : Equiv.Perm P // permutationTypeWord s π = w} ≃ LabelLifts s w.val :=
  { toFun := fun π => ⟨π.val, fun j => congrFun (congrArg Subtype.val π.property) j⟩
    invFun := fun π => ⟨π.val, Subtype.ext (funext π.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- L4-UNIFORM: push forward the actual shared permutation average to a
uniform average over the words of the exact label composition. -/
theorem perm_mean_type_words (I : Instance) {A : Type*} [Fintype A] [DecidableEq A]
    (s : Label I → A) (f : (Label I → A) → ℝ) :
    permMean I (fun π => f (fun j => s (π j))) =
      (∑ w : TypeWords s, f w.val) / (Fintype.card (TypeWords s) : ℝ) := by
  classical
  let p := permutationTypeWord s
  let k := Fintype.card (LabelLifts s s)
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩
  have hh (w : TypeWords s) : Fintype.card {π : Order I // p π = w} = k := by
    obtain ⟨e⟩ := (label_fiber_equinumerous s w.val w.property).2
    exact (Fintype.card_congr (typeWordLiftEquiv s w)).trans (Fintype.card_congr e).symm
  exact uniform_mean_of_constant_fibers p k hk hh (fun w => f w.val)

/-- L4-CONDL: after conditioning on the whole type composition, the exact
finite iid product expectation equals the shared label-shuffle expectation. -/
theorem conditioned_type_mean_eq_perm_mean (I : Instance) {A : Type*} [Fintype A] [DecidableEq A]
    (s : Label I → A) (q : A → ℝ) (hq : ∀ a, 0 < q a) (f : (Label I → A) → ℝ) :
    (∑ w : TypeWords s, wordWeight q w.val * f w.val) /
      (∑ w : TypeWords s, wordWeight q w.val) =
    permMean I (fun π => f (fun j => s (π j))) := by
  classical
  let E := (Finset.univ : Finset (Label I → A)).filter (fun w => ∀ a,
    Fintype.card {j // w j = a} = Fintype.card {i // s i = a})
  have hc (w : Label I → A) : w ∈ E ↔ ∀ a,
      Fintype.card {j // w j = a} = Fintype.card {i // s i = a} := by simp [E]
  have hh (g : (Label I → A) → ℝ) : (∑ w ∈ E, g w) = ∑ w : TypeWords s, g w.val :=
    Finset.sum_subtype E hc g
  have hcard : E.card = Fintype.card (TypeWords s) := by
    rw [Fintype.card_subtype]
  rw [perm_mean_type_words I s f]
  simpa only [hh, hcard] using product_conditioned_type_mean q hq s E (fun w hw => (hc w).mp hw) f

/-- L4-COND-BF: the conditional identity specializes to the real shared cost.
The exact-count event's probability lower bound is a separate obligation. -/
theorem expected_bins_eq_conditioned_type (I : Instance) {A : Type*} [Fintype A] [DecidableEq A]
    (s : Label I → A) (q : A → ℝ) (hq : ∀ a, 0 < q a)
    (sizes : A → ℝ) (hs : ∀ i, I.size i = sizes (s i)) :
    (∑ w : TypeWords s, wordWeight q w.val *
      ((runFrom [] (List.ofFn fun j => sizes (w.val j))).length : ℝ)) /
        (∑ w : TypeWords s, wordWeight q w.val) = expectedBins I := by
  let f (w : Label I → A) : ℝ := (runFrom [] (List.ofFn fun j => sizes (w j))).length
  change (∑ w : TypeWords s, wordWeight q w.val * f w.val) /
    (∑ w : TypeWords s, wordWeight q w.val) = expectedBins I
  apply (conditioned_type_mean_eq_perm_mean I s q hq f).trans
  unfold expectedBins
  apply congrArg (permMean I)
  funext π
  rw [bins_of_size_word I (fun j => sizes (s (π j))) π (fun j => hs (π j))]

end
end BFAsymptotic
