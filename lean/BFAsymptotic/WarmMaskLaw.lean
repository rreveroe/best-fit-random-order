import BFAsymptotic.WarmNoReplacement
import BFAsymptotic.WarmFirstTrial

namespace BFAsymptotic.WarmSampling
open CycleLaw
open scoped Classical

noncomputable section

/-- Uniform law of a remaining labelled item, not of its size class. -/
def uniformLaw (A : Type*) [Fintype A] [Nonempty A] : CycleLaw A where
  weight := fun _ => 1/(Fintype.card A:ℝ)
  nonneg := fun _ => by positivity
  summable := Summable.of_finite
  total := by
    have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := A)))
    simp [tsum_fintype,nsmul_eq_mul,div_eq_mul_inv,hc]

/-- Independent uniform labels agree with the mean over all words,
including repeated labels. -/
theorem mean_word_eq_iid {A : Type*} [Fintype A] [Nonempty A] (n : ℕ) (f : (Fin n → A) → ℝ) :
    (uniformLaw A |>.iid n).average f = mean f := by
  have hw (w : Fin n → A) : ((uniformLaw A).iid n).weight w = ((Fintype.card A : ℝ)^n)⁻¹ := by
    simp [uniformLaw]
  rw [CycleLaw.average,tsum_fintype,mean,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun w _ => by rw [hw,mul_comm])

/-- At the small positions of the fixed mask the letters must be small.
At the other positions, the large labels themselves are fixed, not just
an event about the performance of the block. -/
def MaskEvent {A : Type*} {s l h : ℕ} (e : Fin s ⊕ Fin l ≃ Fin h)
    (small : A → Prop) (largeLabels : Fin l → A) (word : Fin h → A) : Prop :=
  (∀ i, small (word (e (.inl i)))) ∧ (∀ j, word (e (.inr j)) = largeLabels j)

/-- Filling the small coordinates gives a bijection to the full IID words
in the fixed mask and fixed large-letter fiber. -/
def mask_fiber_equiv {A : Type*} {s l h : ℕ} (e : Fin s ⊕ Fin l ≃ Fin h)
    (small : A → Prop) (largeLabels : Fin l → A) :
    {w : Fin h → A // MaskEvent e small largeLabels w} ≃ (Fin s → {a // small a}) where
  toFun w := fun i => ⟨w.val (e (.inl i)),w.property.1 i⟩
  invFun w := ⟨fun j => Sum.elim (fun i => (w i).val) largeLabels (e.symm j), by
    refine ⟨fun i => ?_,fun j => ?_⟩
    · simpa only [e.symm_apply_apply,Sum.elim_inl] using (w i).property
    · simp⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    obtain ⟨p,rfl⟩ := e.surjective i
    cases p with
    | inl j => simp
    | inr j => simpa using (w.property.2 j).symm
  right_inv w := by funext i; exact Subtype.ext (by simp)

/-- Conditioning the uniform independent block on this fixed fiber gives
independent conditional-small letters at the small positions. The formula
continues to hold when there are no small coordinates. -/
theorem mean_masked_small_word {A : Type*} [Fintype A] {s l h : ℕ}
    (e : Fin s ⊕ Fin l ≃ Fin h) (small : A → Prop) (largeLabels : Fin l → A)
    (f : (Fin s → {a // small a}) → ℝ) :
    mean (fun w => f (mask_fiber_equiv e small largeLabels w)) = mean f := by
  let d := mask_fiber_equiv e small largeLabels
  unfold mean
  rw [Fintype.card_congr d]
  congr 1
  exact d.sum_comp f

/-- Combining the fixed mask law and the predictable-padding law. The
pre-fixed selector describes the small-arrival clock; any interposed large
letters and external values may be used when advancing the seen state. -/
theorem mean_masked_padded_trials {H A : Type*} [Fintype A] {s l h : ℕ}
    (e : Fin s ⊕ Fin l ≃ Fin h) (small : A → Prop) [Nonempty {a // small a}]
    (largeLabels : Fin l → A) (takeBefore : H → Bool) (advance : H → {a // small a} → H)
    (history : H) (k : ℕ) (f : (Fin k → {a // small a}) → ℝ) (M : ℝ) (hf : ∀ z, |f z| ≤ M) :
    let p := uniformLaw {a // small a}
    mean (fun w => (p.iid k).average (fun pad => f (PredictableTrials.observe takeBefore advance history s k
       (mask_fiber_equiv e small largeLabels w) pad))) = (p.iid k).average f := by
  let p := uniformLaw {a // small a}
  let g (w : Fin s → {a // small a}) := (p.iid k).average (fun pad =>
    f (PredictableTrials.observe takeBefore advance history s k w pad))
  change mean (fun w => g (mask_fiber_equiv e small largeLabels w)) = (p.iid k).average f
  rw [mean_masked_small_word e small largeLabels g, ← mean_word_eq_iid s g]
  exact PredictableTrials.average_observe p _ _ _ _ _ _ M hf

end
end BFAsymptotic.WarmSampling
