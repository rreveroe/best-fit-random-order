import BFAbsolute.Rank78.FixedBatchHuntDyson
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Field
import BFAbsolute.Rank78.FixedBatchMajor
import BFAbsolute.Rank78.FixedBatchPeakBlocks

namespace BFAbsolute.Rank78.FixedBatch

open BFAbsolute.Head
open scoped BigOperators

noncomputable section

/-- Consecutive classes with entries `p.firstStep`, `2`, and `-2`. -/
def Shape.peakWord (p : Shape) (i : Fin p.size) : ℝ :=
  if (i : ℕ) < p.firstCount then (p.firstStep : ℝ)
  else if (i : ℕ) < p.firstCount + p.twoCount then 2 else -2

private def peakLabelEquiv (p : Shape) :
    (Fin p.firstCount ⊕ Fin p.twoCount) ⊕ Fin p.minusCount ≃ Fin p.size :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def peakSubsetEquiv (p : Shape) :
    Finset (Fin p.firstCount) × (Finset (Fin p.twoCount) × Finset (Fin p.minusCount)) ≃
      Finset (Fin p.size) :=
  (Equiv.prodAssoc _ _ _).symm.trans <|
    (Finset.sumEquiv.toEquiv.symm.prodCongr (Equiv.refl _)).trans <|
      Finset.sumEquiv.toEquiv.symm.trans (peakLabelEquiv p).finsetCongr

private theorem peakWord_first (p : Shape) (i : Fin p.firstCount) :
    p.peakWord (peakLabelEquiv p (Sum.inl (Sum.inl i))) = (p.firstStep : ℝ) := by
  change (if (i : ℕ) < p.firstCount then (p.firstStep : ℝ)
    else if (i : ℕ) < p.firstCount + p.twoCount then 2 else -2) = _
  rw [if_pos i.isLt]

private theorem peakWord_two (p : Shape) (i : Fin p.twoCount) :
    p.peakWord (peakLabelEquiv p (Sum.inl (Sum.inr i))) = 2 := by
  change (if p.firstCount + (i : ℕ) < p.firstCount then (p.firstStep : ℝ)
    else if p.firstCount + (i : ℕ) < p.firstCount + p.twoCount then 2 else -2) = _
  have hi := i.isLt
  have h₁ : ¬p.firstCount + (i : ℕ) < p.firstCount := by omega
  have h₂ : p.firstCount + (i : ℕ) < p.firstCount + p.twoCount := by omega
  rw [if_neg h₁, if_pos h₂]

private theorem peakWord_minus (p : Shape) (i : Fin p.minusCount) :
    p.peakWord (peakLabelEquiv p (Sum.inr i)) = -2 := by
  change (if p.firstCount + p.twoCount + (i : ℕ) < p.firstCount then (p.firstStep : ℝ)
    else if p.firstCount + p.twoCount + (i : ℕ) < p.firstCount + p.twoCount then 2 else -2) = _
  have h₁ : ¬p.firstCount + p.twoCount + (i : ℕ) < p.firstCount := by omega
  have h₂ : ¬p.firstCount + p.twoCount + (i : ℕ) < p.firstCount + p.twoCount := by omega
  rw [if_neg h₁, if_neg h₂]

private theorem peak_subset_sum (p : Shape) (s : Finset (Fin p.firstCount))
    (t : Finset (Fin p.twoCount)) (u : Finset (Fin p.minusCount)) :
    (∑ v ∈ peakSubsetEquiv p (s, t, u), p.peakWord v) =
      (s.card : ℝ) * (p.firstStep : ℝ) + (t.card : ℝ) * 2 - (u.card : ℝ) * 2 := by
  change ∑ v ∈ ((s.disjSum t).disjSum u).map (peakLabelEquiv p).toEmbedding,
    p.peakWord v = _
  rw [Finset.sum_map, Finset.sum_disjSum, Finset.sum_disjSum]
  simp only [Equiv.toEmbedding_apply, peakWord_first, peakWord_two, peakWord_minus,
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem peak_subset_card (p : Shape) (s : Finset (Fin p.firstCount))
    (t : Finset (Fin p.twoCount)) (u : Finset (Fin p.minusCount)) :
    (peakSubsetEquiv p (s, t, u)).card = s.card + t.card + u.card := by
  change (((s.disjSum t).disjSum u).map (peakLabelEquiv p).toEmbedding).card = _
  simp

private theorem sum_by_subset_card {k : ℕ} (f : ℕ → ℝ) :
    (∑ s : Finset (Fin k), f s.card) = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.range (k + 1))
    (g := Finset.card) (fun s : Finset (Fin k) => fun _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using s.card_le_univ))) f]
  simp [Finset.univ_filter_card_eq, Finset.card_powersetCard, nsmul_eq_mul]

private theorem max_sub_eq_natCast (a b : ℕ) :
    max ((a : ℝ) - (b : ℝ)) 0 = ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · have h' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr h')]
  · have h' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
    rw [Nat.sub_eq_zero_of_le (show a ≤ b by omega), Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr h')]

private theorem div_choose_eq_factorial (n r g : ℕ) (hr : r ≤ n) (hg : r = 0 → g = 0) :
    (g : ℝ) / (n.choose r : ℝ) / (r : ℝ) =
      ((g * (r - 1).factorial * (n - r).factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
  cases r with
  | zero => simp [hg rfl]
  | succ k =>
    have hc : (n.choose k.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hr
    have hk : (k.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hnat : n.factorial = n.choose k.succ * k.succ *
        (k.factorial * (n - k.succ).factorial) := by
      simpa only [Nat.factorial_succ, Nat.mul_assoc] using
        (Nat.choose_mul_factorial_mul_factorial hr).symm
    have hreal : (n.factorial : ℝ) = (n.choose k.succ : ℝ) * (k.succ : ℝ) *
        ((k.factorial : ℝ) * ((n - k.succ).factorial : ℝ)) := by exact_mod_cast hnat
    have hpred : k.succ - 1 = k := by omega
    rw [div_div]
    apply (eq_div_iff hn).2
    rw [hreal, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hc hk)]
    simp only [hpred, Nat.cast_mul, mul_assoc]

/-- Labelled Hunt–Dyson for an unequal three-class word, with all arithmetic
in the numerator performed in `ℕ`. -/
theorem Shape.peakFunctional_eq_numerator (p : Shape) :
    peakFunctional id p.peakWord = (tripleNumerator p : ℝ) / (p.size.factorial : ℝ) := by
  rw [peakFunctional_id_eq_subset_sum, ← Equiv.sum_comp (peakSubsetEquiv p)]
  simp only [Fintype.sum_prod_type, peak_subset_sum, peak_subset_card]
  let f (i j l : ℕ) : ℝ :=
    max ((i : ℝ) * (p.firstStep : ℝ) + (j : ℝ) * 2 - (l : ℝ) * 2) 0 /
      (p.size.choose (i + j + l) : ℝ) / ((i + j + l : ℕ) : ℝ)
  change (∑ s : Finset (Fin p.firstCount), ∑ t : Finset (Fin p.twoCount),
    ∑ u : Finset (Fin p.minusCount), f s.card t.card u.card) = _
  simp only [tripleNumerator, Nat.cast_sum, Finset.sum_div]
  rw [sum_by_subset_card (fun i => ∑ t : Finset (Fin p.twoCount),
    ∑ u : Finset (Fin p.minusCount), f i t.card u.card)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sum_by_subset_card (fun j => ∑ u : Finset (Fin p.minusCount), f i j u.card),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sum_by_subset_card (fun l => f i j l), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hir := Finset.mem_range.mp hi
  have hjr := Finset.mem_range.mp hj
  have hlr := Finset.mem_range.mp hl
  have hr : i + j + l ≤ p.size := by unfold Shape.size; omega
  have hg (h : i + j + l = 0) : p.firstStep * i + 2 * j - 2 * l = 0 := by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have hl0 : l = 0 := by omega
    simp [hi0, hj0, hl0]
  have hgain : max ((i : ℝ) * (p.firstStep : ℝ) + (j : ℝ) * 2 - (l : ℝ) * 2) 0 =
      ((p.firstStep * i + 2 * j - 2 * l : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using
      max_sub_eq_natCast (p.firstStep * i + 2 * j) (2 * l)
  dsimp only [f]
  rw [hgain, div_choose_eq_factorial p.size (i + j + l) _ hr hg]
  simp only [tripleTerm, Nat.cast_mul, div_eq_mul_inv, mul_assoc]

private theorem fixedBatchDeck_eq_peakWord (b c d : ℕ) :
    fixedBatchDeck (13 + b + c) (13 + b) c (d : ℝ) 0 =
      (⟨2 + d, 13, b, c⟩ : Shape).peakWord := by
  funext i
  have hcut : 13 + b + c - c = 13 + b := by omega
  simp only [fixedBatchDeck, Shape.peakWord, hcut, ite_self, add_zero,
    Nat.cast_add, Nat.cast_ofNat]
  by_cases h₁ : (i : ℕ) < 13
  · have h₂ : (i : ℕ) < 13 + b := by omega
    simp [h₁, h₂, Nat.not_le.mpr h₂]
  · by_cases h₂ : (i : ℕ) < 13 + b
    · simp [h₁, h₂, Nat.not_le.mpr h₂]
    · simp [h₁, h₂, Nat.le_of_not_gt h₂]

/-- Integer-numerator form for the tight small deck (with zero slack). -/
theorem fixedBatchSmall_peak_eq_numerator :
    peakFunctional id (fixedBatchSmall 177 0) =
      (tripleNumerator smallTable : ℝ) / (Nat.factorial 177 : ℝ) := by
  have h : fixedBatchSmall 177 0 = smallTable.peakWord := by
    simpa only [Nat.cast_one] using fixedBatchDeck_eq_peakWord 78 86 1
  rw [h]
  exact smallTable.peakFunctional_eq_numerator

/-- Integer-numerator form for the tight common middle/large deck. -/
theorem fixedBatchHigh_peak_eq_numerator :
    peakFunctional id (fixedBatchHigh 176) =
      (tripleNumerator highTable : ℝ) / (Nat.factorial 176 : ℝ) := by
  have h : fixedBatchHigh 176 = highTable.peakWord := by
    simpa only [Nat.cast_ofNat] using fixedBatchDeck_eq_peakWord 72 91 2
  rw [h]
  exact highTable.peakFunctional_eq_numerator

end

end BFAbsolute.Rank78.FixedBatch
