import BFAsymptotic.WarmFullBlockMean
import BFAsymptotic.WarmCalendarWindow
import BFAsymptotic.WarmResidualLaw

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section

variable {k r h u : ℕ}

/-- An enumeration of the actual remaining labels. The reference full
order is used only to enumerate the complement of the fixed prefix. -/
def residualLabels (past : Good (k+r) k) (reference : FixedPrefix past) : Fin r ↪ Fin (k+r) :=
  ((fixed_prefix_residual_equiv past reference).toEmbedding).trans (Function.Embedding.subtype _)

private theorem regular_window_site_wor (P : CausalPolicy (Fin (k+r)) (k+r) u) (hh : h ≤ r) (j : Fin h) :
    (P.regularWindow k h (Nat.add_le_add_left hh k)).site j = finSumFinEquiv (Sum.inr (j.castLE hh)) := by
  apply Fin.ext
  change k+j.val = ((finSumFinEquiv (m := k) (n := r)) (.inr (j.castLE hh))).val
  rw [finSumFinEquiv_apply_right,Fin.coe_natAdd,Fin.coe_castLE]

private theorem reference_agrees_at_past (P : CausalPolicy (Fin (k+r)) (k+r) u) (past : Good (k+r) k)
    (reference obs : FixedPrefix past) (i : Fin (k+r)) (hi : (P.calendar (.inl i)).val < P.regularCut k) :
    reference.val i = obs.val i := by
  let j : Fin k := ⟨i.val,(P.lt_regularCut k i).mp hi⟩
  have he : i = finSumFinEquiv (Sum.inl j) := Fin.ext rfl
  calc
    reference.val i = reference.val (finSumFinEquiv (Sum.inl j)) := congrArg reference.val he
    _ = obs.val (finSumFinEquiv (Sum.inl j)) := (reference.property j).trans (obs.property j).symm
    _ = obs.val i := congrArg obs.val he.symm

/-- The two block-word means coincide with the actual conditioned scores
on the original permutation fiber. No performance information is included
in the conditioning key. -/
theorem conditioned_block_score_means (P : CausalPolicy (Fin (k+r)) (k+r) u) (hh : h ≤ r)
    (initial : State) (size : Fin (k+r) → ℝ) (reserved : Finset (Fin (k+r)))
    (past : Good (k+r) k) (reference : FixedPrefix past) :
    let D := P.regularWindow k h (Nat.add_le_add_left hh k)
    let label := residualLabels past reference
    let C (w : Fin h → Fin r) := (D.countWord initial size reference.val label w:ℝ)
    let Z (w : Fin h → Fin r) := (D.scoreWord initial size reference.val label reserved w:ℝ)
    (mean (fun π : FixedPrefix past => ((blockCompletions (P.run initial size π.val) D.start D.stop).card:ℝ)) =
      mean (fun π => C (prefixWord r h hh π).val)) ∧
    (mean (fun π : FixedPrefix past => (virtualBlockScore (P.run initial size π.val) D.start D.stop reserved:ℝ)) =
      mean (fun π => Z (prefixWord r h hh π).val)) := by
  dsimp only
  let D := P.regularWindow k h (Nat.add_le_add_left hh k)
  let e := fixed_prefix_residual_equiv past reference
  let toFixed : Equiv.Perm (Fin r) ≃ FixedPrefix past :=
    { toFun := fun σ => (fixed_prefix_residual_equiv past).symm (σ.trans e)
      invFun := fun π => (fixed_prefix_residual_equiv past π).trans e.symm
      left_inv := by intro σ; ext j; simp
      right_inv := by intro π; apply (fixed_prefix_residual_equiv past).injective; ext j; simp }
  have he (σ : Equiv.Perm (Fin r)) (j : Fin h) :
      residualLabels past reference ((prefixWord r h hh σ).val j) = (toFixed σ).val (D.site j) := by
    rw [regular_window_site_wor P hh j]
    have hm := (fixed_prefix_residual_equiv past).apply_symm_apply (σ.trans e)
    have hc := congrArg (fun z : Fin r ≃ Unseen past => (z (j.castLE hh)).val) hm
    exact hc.symm
  constructor
  · rw [← mean_comp toFixed]
    apply congrArg mean
    funext σ
    exact congrArg (fun v : ℕ => (v:ℝ)) ((D.word_agrees_with_replay initial size reference.val (toFixed σ).val
      (residualLabels past reference) reserved (prefixWord r h hh σ).val
      (reference_agrees_at_past P past reference (toFixed σ)) (he σ)).1.symm)
  · rw [← mean_comp toFixed]
    apply congrArg mean
    funext σ
    exact congrArg (fun v : ℕ => (v:ℝ)) ((D.word_agrees_with_replay initial size reference.val (toFixed σ).val
      (residualLabels past reference) reserved (prefixWord r h hh σ).val
      (reference_agrees_at_past P past reference (toFixed σ)) (he σ)).2.symm)

/-- Calendar form of the full-block comparison, with expectation over
actual permutations having the given realised earlier prefix. -/
theorem conditioned_full_block (P : CausalPolicy (Fin (k+r)) (k+r) u) (hr : 0 < r) (hh : h ≤ r)
    (initial : State) (size : Fin (k+r) → ℝ) (reserved : Finset (Fin (k+r)))
    (past : Good (k+r) k) (reference : FixedPrefix past) (g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let D := P.regularWindow k h (Nat.add_le_add_left hh k)
    residualBlockKappa size (residualLabels past reference) reserved *
      mean (fun π : FixedPrefix past => ((blockCompletions (P.run initial size π.val) D.start D.stop).card:ℝ)) ≤
      mean (fun π : FixedPrefix past => (virtualBlockScore (P.run initial size π.val) D.start D.stop reserved:ℝ))+
        2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r := by
  dsimp only
  obtain ⟨hc,hz⟩ := conditioned_block_score_means P hh initial size reserved past reference
  rw [hc,hz]
  exact (P.regularWindow k h (Nat.add_le_add_left hh k)).full_block_wor hr hh initial size reference.val
    (residualLabels past reference) reserved g hg hI hA

end
end BFAsymptotic.WarmClock
