import BFAbsolute.Head.PeakConvex
import BFAbsolute.Prefix.Subsets
import Mathlib.Data.Fintype.Powerset

/-! Generic subset identity from Head/MajorizationLMNumeric. The local
version avoids importing the old numerical proof family. -/
namespace BFAbsolute.Rank78.FixedBatch

open BFShared BFAbsolute.Prefix BFAbsolute.Head
open scoped BigOperators

/-- Labelled Hunt–Dyson, with the outer prefix-size sum absorbed into the
sum over all subsets. The empty subset contributes zero. -/
theorem peakFunctional_id_eq_subset_sum {n : ℕ} (x : Fin n → ℝ) :
    peakFunctional id x = ∑ s : Finset (Fin n),
      max (∑ i ∈ s, x i) 0 / (n.choose s.card : ℝ) / (s.card : ℝ) := by
  let g (s : Finset (Fin n)) : ℝ :=
    max (∑ i ∈ s, x i) 0 / (n.choose s.card : ℝ) / (s.card : ℝ)
  unfold peakFunctional permPeak
  simp only [id_eq]
  rw [hunt_dyson_of_invariant _ (fin_perm_position_invariant n x)]
  change _ = ∑ s, g s
  calc
    _ = ∑ t ∈ Finset.range n, ∑ s ∈ labelSubsets n (t + 1), g s := by
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      simp only [height_wordStep_eq_sum_cast _ htn]
      change ((𝔼 π : Equiv.Perm (Fin n), prefixPositive x htn π) / ((t : ℝ) + 1)) = _
      rw [prefix_positive_eq_uniform_subsets, Fintype.expect_eq_sum_div_card, Fintype.card_coe,
        card_labelSubsets, Finset.univ_eq_attach,
        Finset.sum_attach _ (fun s : Finset (Fin n) => max (∑ i ∈ s, x i) 0)]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [g, mem_labelSubsets.mp hs, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    _ = ∑ t ∈ Finset.range (n + 1), ∑ s ∈ labelSubsets n t, g s := by
      rw [Finset.sum_range_succ']
      have h0 : ∑ s ∈ labelSubsets n 0, g s = 0 :=
        Finset.sum_eq_zero fun s hs => by simp [g, mem_labelSubsets.mp hs]
      rw [h0, add_zero]
    _ = _ := by
      simp only [labelSubsets, ← Finset.univ_filter_card_eq]
      exact Finset.sum_fiberwise_of_maps_to (fun s _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using s.card_le_univ))) g

end BFAbsolute.Rank78.FixedBatch
