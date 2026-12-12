import BFAbsolute.Head.DosaSgallPerturbAffine
import BFAbsolute.Head.DosaSgallPerturbCert

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- The strict model needed when a normalization rearranges bin indices. -/
def DistinctSubsetSums (I : Instance) : Prop :=
  Function.Injective (fun S : Finset (Label I) => ∑ a ∈ S, I.size a)

/-- A rational instance and a fixed labelled order admit a rational
perturbation with distinct subset sums and the same complete BF trace. A
chosen feasible optimal assignment remains feasible; `opt` cannot increase.
This yields an exact generic-model reduction for violations, not a statement
that the perturbation preserves every permutation of the input. -/
theorem rational_generic_trace (I : Instance) (π : Order I)
    (hI : ∀ a, ∃ q : ℚ, I.size a = (q : ℝ)) :
    ∃ (J : Instance) (σ : Order J) (hN : I.n = J.n),
      (∀ a, ∃ q : ℚ, J.size a = (q : ℝ)) ∧ DistinctSubsetSums J ∧
      opt J ≤ opt I ∧ bins J σ = bins I π ∧
      ∀ j : Fin I.n, destAt J σ (j.cast hN) = destAt I π j := by
  classical
  let d (a : Label I) : ℚ := rankWeights I.n (π.symm a)
  have hd (a : Label I) : 0 ≤ d a := by dsimp only [d]; positivity
  obtain ⟨ε, hε, _, h, hrat⟩ := exists_rat_perturbAffine I d hd hI 1 (by norm_num)
  let x := perturbAffineSize I d (ε : ℝ)
  let α : ℝ := 1 - (perturbAffineC d : ℝ) * (ε : ℝ)
  have hβ : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hform (a : Label I) : x a = α * I.size a + (ε : ℝ) * (rankWeights I.n (π.symm a) : ℝ) := by
    simp [x, α, d, perturbAffineSize]
  have hr := traceRefinement_of_rank_weights I π x α (ε : ℝ) hβ hform h.strict h.fit_iff
  let J : Instance := ⟨I.n, I.n_pos, x, h.size_pos, h.size_le_one⟩
  have hreplay : bins J π = bins I π ∧ ∀ j : Fin I.n, destAt J π j = destAt I π j :=
    replay_refined_sizes I π x h.size_pos h.size_le_one hr
  have hopt : opt J ≤ opt I := by
    obtain ⟨f, hf⟩ := (opt_spec I).2.1
    apply (opt_spec J).2.2 _
    refine ⟨f, fun j => ?_⟩
    exact (h.fit_iff (Finset.univ.filter fun i : Label I => f i = j)).2 (hf j)
  refine ⟨J, π, rfl, hrat, ?_, hopt, hreplay.1, hreplay.2⟩
  exact distinct_ranked_subset_sums I π x α (ε : ℝ) hβ hform h.strict

/-- A counterexample to the exact rational cap can be chosen in the strict
subset-sum model. The restricted cap is still a premise, not a proved result. -/
theorem cap_of_generic_rational
    (h : ∀ (I : Instance), (∀ a, ∃ q : ℚ, I.size a = (q : ℝ)) → DistinctSubsetSums I →
      ∀ π : Order I, bins I π ≤ (17 * opt I) / 10)
    (I : Instance) (hI : ∀ a, ∃ q : ℚ, I.size a = (q : ℝ)) (π : Order I) :
    bins I π ≤ (17 * opt I) / 10 := by
  obtain ⟨J, σ, _, hJ, hdis, ho, hb, _⟩ := rational_generic_trace I π hI
  rw [← hb]
  exact (h J hJ hdis σ).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ ho))

end BFAbsolute.DosaSgall
