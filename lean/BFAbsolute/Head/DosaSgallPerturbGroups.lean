import BFAbsolute.Head.DosaSgallPerturb
import Mathlib.Data.Finset.Union
import Mathlib.Data.Rat.BigOperators

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- Grouping surviving labels into disjoint nonempty blocks preserves strict
separation of subset sums. Singleton blocks express deletions/reindexings,
and one non-singleton block expresses a merge of distinct receipts. -/
theorem subset_sums_injective_of_disjoint_blocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : α → ℝ) (bucket : β → Finset α)
    (hInj : Function.Injective (fun S : Finset α => ∑ a ∈ S, w a))
    (hn : ∀ b, (bucket b).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (bucket i) (bucket j)) :
    Function.Injective (fun T : Finset β => ∑ b ∈ T, ∑ a ∈ bucket b, w a) := by
  classical
  have hsum (T : Finset β) : ∑ a ∈ T.biUnion bucket, w a = ∑ b ∈ T, ∑ a ∈ bucket b, w a :=
    Finset.sum_biUnion (fun i _ j _ h => hd i j h)
  have hsubset (S T : Finset β) (h : S.biUnion bucket ⊆ T.biUnion bucket) : S ⊆ T := by
    intro b hb
    obtain ⟨a, ha⟩ := hn b
    have hU : a ∈ S.biUnion bucket := Finset.mem_biUnion.mpr ⟨b, hb, ha⟩
    obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp (h hU)
    have heq : b = c := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd b c hn) ha hac
    exact heq.symm ▸ hc
  intro S T h
  have he : (∑ a ∈ S.biUnion bucket, w a) = ∑ a ∈ T.biUnion bucket, w a := by
    rw [hsum S, hsum T]
    exact h
  have hST := hInj he
  exact Finset.Subset.antisymm (hsubset S T hST.le) (hsubset T S hST.ge)

/-- Grouped sizes are rational whenever the original sizes are rational. -/
theorem block_sum_rational {α : Type*} (w : α → ℝ) (h : ∀ a, ∃ q : ℚ, w a = (q : ℝ))
    (S : Finset α) : ∃ q : ℚ, (∑ a ∈ S, w a) = (q : ℝ) := by
  classical
  choose q hq using h
  exact ⟨∑ a ∈ S, q a, by simp only [Rat.cast_sum, hq]⟩

/-- On existence of a violating rational order, the same violation can be
carried out with all distinct subset sums. -/
theorem exists_generic_rational_violation
    (hbad : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = (q : ℝ)) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = (q : ℝ)) ∧
      DistinctSubsetSums I ∧ ¬ bins I π ≤ (17 * opt I) / 10 := by
  obtain ⟨I, π, hI, h⟩ := hbad
  obtain ⟨J, σ, _, hJ, hgeneric, ho, hb, _⟩ := rational_generic_trace I π hI
  refine ⟨J, σ, hJ, hgeneric, ?_⟩
  intro hJcap
  apply h
  rw [← hb]
  exact hJcap.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ ho))

end BFAbsolute.DosaSgall
