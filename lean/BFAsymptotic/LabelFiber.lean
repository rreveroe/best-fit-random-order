import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

namespace BFAsymptotic

/-- The permutation sends a position to a label, not the other way around. -/
abbrev LabelLifts {P A : Type*} (s w : P → A) :=
  {π : Equiv.Perm P // ∀ j, s (π j) = w j}

/-- L4-FIB. For a word of the prescribed multiplicities its label fiber is
nonempty and equinumerous with the fiber of the reference word. The equivalence
itself witnesses equality of multiplicities; no probability law is assumed. -/
theorem label_fiber_equinumerous {P A : Type*} [Fintype P] [DecidableEq A]
    (s w : P → A)
    (counts : ∀ a, Fintype.card {j // w j = a} = Fintype.card {i // s i = a}) :
    Nonempty (LabelLifts s w) ∧ Nonempty (LabelLifts s s ≃ LabelLifts s w) := by
  let e (a : A) : {j // w j = a} ≃ {i // s i = a} := Fintype.equivOfCardEq (counts a)
  let τ : Equiv.Perm P := Equiv.ofFiberEquiv e
  have align (j : P) : s (τ j) = w j := Equiv.ofFiberEquiv_map e j
  refine ⟨⟨⟨τ, align⟩⟩, ⟨?_⟩⟩
  exact {
    toFun := fun π => ⟨τ.trans π.val, fun j => (π.property (τ j)).trans (align j)⟩
    invFun := fun π => ⟨τ.symm.trans π.val, fun j => by
      change s (π.val (τ.symm j)) = s j
      rw [π.property, ← align (τ.symm j), τ.apply_symm_apply]⟩
    left_inv := fun π => by
      apply Subtype.ext
      apply Equiv.ext
      intro j
      change π.val (τ (τ.symm j)) = π.val j
      rw [τ.apply_symm_apply]
    right_inv := fun π => by
      apply Subtype.ext
      apply Equiv.ext
      intro j
      change π.val (τ.symm (τ j)) = π.val j
      rw [τ.symm_apply_apply]
  }

end BFAsymptotic
