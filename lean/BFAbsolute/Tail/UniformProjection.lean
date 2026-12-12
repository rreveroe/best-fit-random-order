import BFAbsolute.Prefix.WithoutReplacement

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

private def toProjectStock (I : Instance) (S : Finset (Label I)) (π : Order I) :
    Fin (project I S π).length ≃ ↥S :=
  (List.Nodup.getEquiv _ (project_nodup I S π)).trans (Equiv.subtypeEquivRight (mem_project I S π))

private theorem project_length (I : Instance) (S : Finset (Label I)) (π : Order I) :
    (project I S π).length = S.card := by
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr (toProjectStock I S π)

/-- Project to the ordered stock itself, using a fixed numbering for slot indices. -/
def projectOrder (I : Instance) (S : Finset (Label I)) (π : Order I) : Equiv.Perm ↥S :=
  (S.equivFin.trans (finCongr (project_length I S π).symm)).trans (toProjectStock I S π)

def projectWordOf (I : Instance) (S : Finset (Label I)) (ρ : Equiv.Perm ↥S) : List (Label I) :=
  List.ofFn (fun j : Fin S.card => (ρ (S.equivFin.symm j)).val)

theorem projectWordOf_injective (I : Instance) (S : Finset (Label I)) : Function.Injective (projectWordOf I S) := by
  intro π ρ he
  have hh := List.ofFn_injective he
  apply Equiv.ext
  intro a
  apply Subtype.ext
  have h := congrFun hh (S.equivFin a)
  simpa only [Equiv.symm_apply_apply] using h

theorem projectWordOf_nodup (I : Instance) (S : Finset (Label I)) (ρ : Equiv.Perm ↥S) :
    (projectWordOf I S ρ).Nodup :=
  List.nodup_ofFn_ofInjective (Subtype.val_injective.comp (ρ.injective.comp S.equivFin.symm.injective))

theorem mem_projectWordOf (I : Instance) (S : Finset (Label I)) (ρ : Equiv.Perm ↥S) (a : Label I) :
    a ∈ projectWordOf I S ρ ↔ a ∈ S := by
  rw [projectWordOf, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact (ρ (S.equivFin.symm j)).property
  · intro ha
    refine ⟨S.equivFin (ρ.symm ⟨a, ha⟩), ?_⟩
    simp

theorem projectWordOf_projectOrder (I : Instance) (S : Finset (Label I)) (π : Order I) :
    projectWordOf I S (projectOrder I S π) = project I S π := by
  unfold projectWordOf
  apply List.ext_getElem (by simp [project_length I S π])
  intro j hj h
  simp only [List.getElem_ofFn, projectOrder, Equiv.trans_apply, Equiv.apply_symm_apply,
    toProjectStock, Equiv.subtypeEquivRight_apply]
  rfl

private theorem projectOrder_fiber_card (I : Instance) (S : Finset (Label I)) (ρ : Equiv.Perm ↥S) :
    Fintype.card {π : Order I // projectOrder I S π = ρ} = I.n.factorial / S.card.factorial := by
  let w := projectWordOf I S ρ
  have h (π : Order I) : projectOrder I S π = ρ ↔ project I S π = w := by
    rw [← projectWordOf_projectOrder I S π]
    exact (projectWordOf_injective I S).eq_iff.symm
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
  exact project_fiber_card I S w (projectWordOf_nodup I S ρ) (mem_projectWordOf I S ρ)

/-- The word on any fixed stock is uniformly shuffled, regardless of its
position in the larger input. This applies to an empty stock too. -/
theorem projectOrder_expect (I : Instance) (S : Finset (Label I)) (F : Equiv.Perm ↥S → ℝ) :
    permMean I (fun π => F (projectOrder I S π)) = 𝔼 ρ : Equiv.Perm ↥S, F ρ := by
  classical
  let d : ℝ := (I.n.factorial / S.card.factorial : ℕ)
  have hsum (f : Equiv.Perm ↥S → ℝ) : (∑ π : Order I, f (projectOrder I S π)) = d * ∑ ρ, f ρ := by
    rw [← Fintype.sum_fiberwise (projectOrder I S)]
    have he (ρ : Equiv.Perm ↥S) : (∑ π : {π : Order I // projectOrder I S π = ρ}, f (projectOrder I S π.val)) = d * f ρ := by
      have hπ (π : {π : Order I // projectOrder I S π = ρ}) : f (projectOrder I S π.val) = f ρ := congrArg f π.property
      simp only [hπ, Finset.sum_const, Finset.card_univ, projectOrder_fiber_card, nsmul_eq_mul, d]
    simp_rw [he, Finset.mul_sum]
  have hcard : (Fintype.card (Order I) : ℝ) = d * (Fintype.card (Equiv.Perm ↥S) : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hsum (fun _ => 1)
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hcard
    exact (perm_card_pos I).ne' hcard
  rw [permMean_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum F, hcard]
  exact mul_div_mul_left _ _ hd

end

end BFAbsolute.Tail
