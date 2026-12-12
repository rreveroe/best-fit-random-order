import BFAbsolute.Head.TopCut

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
open scoped BigOperators

/-- Increasing any signed coordinates can only increase the fixed-order peak. -/
theorem word_peak_mono {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) :
    peak (wordStep x) n ≤ peak (wordStep y) n := by
  apply Finset.sup'_le _ _ _
  intro t ht
  have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hy := height_le_peak (wordStep y) ht'
  refine le_trans ?_ hy
  rw [height_wordStep_eq_sum_cast _ ht', height_wordStep_eq_sum_cast _ ht']
  exact Finset.sum_le_sum fun i _ => h (i.castLE ht')

/-- Actual clipped quarter-price peak is covered by augmented signed increments
with the usual debit budget and any further nonnegative virtual gains. -/
theorem clipped_le_padded_peak (I : Instance) (v : ℕ) (d f : Fin (I.n + v) → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, d i ≤ deficit I)
    (σ : Equiv.Perm (Fin (I.n + v))) :
    clipped I 0 (realOrder σ) ≤ peak (wordStep (fun j =>
      liftIncrement (fun i => (4 / 3 : ℝ) * I.size i - price (1 / 4) (I.size i)) d (σ j) + f (σ j)))
      (I.n + v) := by
  exact (clipped_le_augmented_peak I 0 v d hd (by simpa using hs) σ).trans
    (word_peak_mono (fun i => le_add_of_nonneg_right (hf (σ i))))

/-- Integrate the actual top-layer bill on the same padded permutation space.
The pointwise cap and the peak law comparison remain separate obligations. -/
theorem expected_quarter_top_le_of_padded (I : Instance) (C : ℕ)
    (hC : 1 + (3 / 2 : ℝ) * (opt I : ℝ) < (C : ℝ)) (hB : ∀ π, bins I π ≤ C)
    (u : ℝ) (hu : u < 6 * (C : ℝ) - 9 * (opt I : ℝ) - 5)
    (v : ℕ) (d f : Fin (I.n + v) → ℝ) (hd : ∀ i, 0 ≤ d i) (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i, d i ≤ deficit I) :
    expectedBins I ≤ (C : ℝ) - 1 +
      (𝔼 σ : Equiv.Perm (Fin (I.n + v)),
        max (6 * peak (wordStep (fun j => liftIncrement (fun i =>
          (4 / 3 : ℝ) * I.size i - price (1 / 4) (I.size i)) d (σ j) + f (σ j))) (I.n + v) - u) 0) /
        (6 * (C : ℝ) - 9 * (opt I : ℝ) - 5 - u) := by
  refine (expected_quarter_top_le_of_augmented I C hC hB u hu v d hd hs).trans ?_
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hu.le)
  apply Finset.expect_le_expect
  intro σ _
  apply max_le_max_right
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact word_peak_mono (fun i => le_add_of_nonneg_right (hf (σ i)))

end BFAbsolute.Head
