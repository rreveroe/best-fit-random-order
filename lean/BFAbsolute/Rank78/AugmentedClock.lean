import BFAbsolute.Rank78.Augmentation
import BFAbsolute.Rank78.ProductCompare

namespace BFAbsolute.Rank78

open BFShared

noncomputable section

/-- On each row four coordinates fill volume, and the `none` coordinate
carries a possible extra negative debit. These are clock positions only. -/
abbrev VirtualLabel (I : Instance) := Fin (opt I) × Option (Fin 4)

def physicalVirtualEquiv {I : Instance} (f : Label I → Fin (opt I)) :
    (Label I ⊕ VirtualLabel I) ≃ AugLabel f where
  toFun
    | .inl a => realLift f a
    | .inr (j, none) => ⟨j,none⟩
    | .inr (j, some v) => ⟨j,some (.inr v)⟩
  invFun
    | ⟨j, none⟩ => .inr (j,none)
    | ⟨_, some (.inl a)⟩ => .inl a.val
    | ⟨j, some (.inr a)⟩ => .inr (j,some a)
  left_inv a := by
    rcases a with a | ⟨j,v⟩
    · rfl
    · cases v <;> rfl
  right_inv y := by
    rcases y with ⟨j,o⟩
    rcases o with _ | (a | a)
    · rfl
    · obtain ⟨a,ha⟩ := a
      subst j
      rfl
    · rfl

@[simp] theorem physicalVirtualEquiv_real {I : Instance} (f : Label I → Fin (opt I)) (a : Label I) :
    physicalVirtualEquiv f (Sum.inl a) = realLift f a := rfl

/-- Exact cardinality of the enlarged support. In particular the canonical
fee comparator fits without introducing an additional choice of padding
length at each pivot. -/
theorem augLabel_card {I : Instance} (f : Label I → Fin (opt I)) :
    Fintype.card (AugLabel f) = I.n + 5*opt I := by
  rw [← Fintype.card_congr (physicalVirtualEquiv f)]
  simp [VirtualLabel, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

def splitAugTicks {I : Instance} (f : Label I → Fin (opt I)) (m : ℕ) :
    (AugLabel f → Fin m) ≃ ((Label I → Fin m) × (VirtualLabel I → Fin m)) where
  toFun x := (fun a => x (realLift f a), fun a => x (physicalVirtualEquiv f (.inr a)))
  invFun x := fun a => Sum.elim x.1 x.2 ((physicalVirtualEquiv f).symm a)
  left_inv x := by
    funext a
    obtain ⟨s,rfl⟩ := (physicalVirtualEquiv f).surjective a
    change Sum.elim (fun a => x (realLift f a)) (fun v => x ((physicalVirtualEquiv f) (.inr v)))
      ((physicalVirtualEquiv f).symm ((physicalVirtualEquiv f) s)) = x ((physicalVirtualEquiv f) s)
    rw [Equiv.symm_apply_apply]
    cases s <;> rfl
  right_inv x := by
    apply Prod.ext <;> funext a
    · change Sum.elim x.1 x.2 ((physicalVirtualEquiv f).symm ((physicalVirtualEquiv f) (.inl a))) = x.1 a
      rw [Equiv.symm_apply_apply]
      rfl
    · change Sum.elim x.1 x.2 ((physicalVirtualEquiv f).symm ((physicalVirtualEquiv f) (.inr a))) = x.2 a
      rw [Equiv.symm_apply_apply]
      rfl

/-- Reading only the physical labels of the augmented independent tick
vector gives their exact product law. Extra virtual labels never enter BF. -/
theorem augTicks_real_mean {I : Instance} (f : Label I → Fin (opt I)) {m : ℕ} (hm : 0 < m)
    (F : (Label I → Fin m) → ℝ) :
    finiteMean (fun x : AugLabel f → Fin m => F (fun a => x (realLift f a))) = finiteMean F := by
  letI : Nonempty (VirtualLabel I → Fin m) := ⟨fun _ => ⟨0,hm⟩⟩
  calc
    _ = finiteMean (fun x : (Label I → Fin m) × (VirtualLabel I → Fin m) => F x.1) :=
      finiteMean_equiv (splitAugTicks f m) (fun x => F x.1)
    _ = _ := by rw [finiteMean_prod]; simp only [finiteMean_const]

end

end BFAbsolute.Rank78
