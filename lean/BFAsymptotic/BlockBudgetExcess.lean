import BFAsymptotic.TemplateBlockBudget
import BFAsymptotic.TemplateSubsetLaw

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- Positive overspend in one block relative to the full-input
proportional restricted budget. -/
def blockOverspend (J : Instance) (h : ℕ) (W : Finset (Label J)) : ℝ :=
  max 0 ((restrictedCost J W:ℝ)-(h:ℝ)*restrictedCost J Finset.univ/J.n)

private theorem sample_positions_identity (J : Instance) {h : ℕ} (hh : h ≤ J.n) (π : Order J) :
    prefixLabels J hh π = (prefixLabels J hh (Equiv.refl _)).map π.toEmbedding := by
  unfold prefixLabels
  rw [Finset.map_map]
  rfl

private theorem fixed_law_common {J : Instance} {h : ℕ} (R : Finset (Label J)) (hc : R.card = h)
    (f : Finset (Label J) → ℝ) :
    permMean J (fun π => f (R.map π.toEmbedding)) = mean (fun W : FixedSizeSubsets J h => f W.val) := by
  subst h
  exact uniform_fixed_positions J R (fun W => f W.val)

/-- U2: expectation of the positive part for a uniformly chosen subset
of h distinct labels. The theorem needs only the original instance and
the sample size. All rounding and matching witnesses are internal. -/
theorem block_budget_excess (J : Instance) (h : ℕ) (hp : 0 < h) (hh : h ≤ J.n) :
    mean (fun W : FixedSizeSubsets J h => blockOverspend J h W.val) ≤ 12*(1+(h:ℝ)^(2/3:ℝ)) := by
  let R := prefixLabels J hh (Equiv.refl _)
  rw [← fixed_law_common R (prefixLabels_card J hh _) (blockOverspend J h)]
  have he : (fun π : Order J => blockOverspend J h (R.map π.toEmbedding)) =
      fun π : Order J => blockOverspend J h (prefixLabels J hh π) :=
    funext fun π => congrArg (blockOverspend J h) (sample_positions_identity J hh π).symm
  rw [he]
  exact prefix_block_budget_excess J h hp hh

/-- Fixed positions, not just a prefix, give the same distribution. -/
theorem fixed_block_budget_excess (J : Instance) (R : Finset (Label J)) (h : ℕ) (hp : 0 < h) (hc : R.card = h) :
    permMean J (fun π => blockOverspend J h (R.map π.toEmbedding)) ≤ 12*(1+(h:ℝ)^(2/3:ℝ)) := by
  rw [fixed_law_common R hc]
  apply block_budget_excess J h hp
  exact hc ▸ (by simpa using Finset.card_le_univ R)

/-- Post-hoc selection (in particular the choice of a suffix of the
calendar) only deletes nonnegative summands in the original experiment.
No new uniform sampling premise is imposed after the selection. -/
theorem selected_blocks_budget_excess (J : Instance) {Γ : Type*} [Fintype Γ]
    (R : Γ → Finset (Label J)) (h : ℕ) (hp : 0 < h) (hc : ∀ i, (R i).card = h)
    (selected : Order J → Finset Γ) :
    permMean J (fun π => ∑ j ∈ selected π, blockOverspend J h ((R j).map π.toEmbedding)) ≤
      (Fintype.card Γ:ℝ)*12*(1+(h:ℝ)^(2/3:ℝ)) := by
  let f (j : Γ) (π : Order J) := blockOverspend J h ((R j).map π.toEmbedding)
  have hmono := permMean_mono J (fun π => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (selected π))
    (fun j _ _ => (le_max_left 0 _ : 0 ≤ f j π)))
  have hsplit : (permMean J fun π => ∑ j, f j π) = ∑ j, permMean J (f j) := by
    unfold permMean
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  refine hmono.trans ?_
  change (permMean J fun π => ∑ j, f j π) ≤ _
  rw [hsplit]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun (j : Γ) _ => fixed_block_budget_excess J (R j) h hp (hc j))
  simpa [f,nsmul_eq_mul,mul_assoc] using H

end
end BFAsymptotic
