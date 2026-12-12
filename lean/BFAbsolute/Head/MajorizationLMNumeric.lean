import BFAbsolute.Head.MajorizationLM
import BFAbsolute.Prefix.Subsets
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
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

private theorem sum_by_subset_card {k : ℕ} (f : ℕ → ℝ) :
    (∑ s : Finset (Fin k), f s.card) = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.range (k + 1))
    (g := Finset.card) (fun s : Finset (Fin k) => fun _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using s.card_le_univ))) f]
  simp [Finset.univ_filter_card_eq, Finset.card_powersetCard, nsmul_eq_mul]

private def lmLabelEquiv (k : ℕ) : Fin k ⊕ (Fin k ⊕ Fin k) ≃ Fin (3 * k) :=
  let e : Fin k ⊕ (Fin k ⊕ Fin k) ≃ Fin 3 × Fin k :=
    { toFun := Sum.elim (fun j => (0, j)) (Sum.elim (fun j => (1, j)) (fun j => (2, j)))
      invFun := fun ij => Fin.cases (Sum.inl ij.2)
        (Fin.cases (Sum.inr (Sum.inl ij.2)) (fun _ => Sum.inr (Sum.inr ij.2))) ij.1
      left_inv := by rintro (j | j | j) <;> rfl
      right_inv := by rintro ⟨i, j⟩; fin_cases i <;> rfl }
  e.trans finProdFinEquiv

private def lmSubsetEquiv (k : ℕ) :
    Finset (Fin k) × (Finset (Fin k) × Finset (Fin k)) ≃ Finset (Fin (3 * k)) :=
  ((Equiv.refl _).prodCongr Finset.sumEquiv.toEquiv.symm).trans <|
    Finset.sumEquiv.toEquiv.symm.trans (lmLabelEquiv k).finsetCongr

private theorem lm_subset_sum (k : ℕ) (p a b : ℝ) (s t u : Finset (Fin k)) :
    (∑ j ∈ lmSubsetEquiv k (s, t, u), lmComparisonWord k p a b j) =
      (s.card : ℝ) * p + ((t.card : ℝ) * a + (u.card : ℝ) * b) := by
  change ∑ j ∈ (s.disjSum (t.disjSum u)).map (lmLabelEquiv k).toEmbedding,
    lmComparisonWord k p a b j = _
  rw [Finset.sum_map, Finset.sum_disjSum, Finset.sum_disjSum]
  simp [lmLabelEquiv, lmComparisonWord, threeEntryRow, nsmul_eq_mul]

/-- The three class counts and their binomial multiplicities, with the empty
count triple contributing zero. Uses the same expression over reals or rationals. -/
def lmBinomialMean {K : Type*} [Field K] [LinearOrder K] (k : ℕ) (p a b : K) : K :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1),
    (k.choose i : K) * ((k.choose j : K) * ((k.choose l : K) *
      (max ((i : K) * p + ((j : K) * a + (l : K) * b)) 0 /
        ((3 * k).choose (i + (j + l)) : K) / ((i + (j + l) : ℕ) : K))))

/-- Exact class-count compression of the labelled Hunt–Dyson subset formula.
Each count triple is weighted by the product of its three binomial coefficients. -/
theorem lmComparison_peak_mean_eq_binomial (k : ℕ) (p a b : ℝ) :
    peakFunctional id (lmComparisonWord k p a b) = lmBinomialMean k p a b := by
  rw [peakFunctional_id_eq_subset_sum, ← Equiv.sum_comp (lmSubsetEquiv k)]
  simp only [Fintype.sum_prod_type]
  let f (i j l : ℕ) : ℝ := max ((i : ℝ) * p + ((j : ℝ) * a + (l : ℝ) * b)) 0 /
    ((3 * k).choose (i + (j + l)) : ℝ) / ((i + (j + l) : ℕ) : ℝ)
  have hcard (s t u : Finset (Fin k)) : (lmSubsetEquiv k (s, t, u)).card =
      s.card + (t.card + u.card) := by
    change ((s.disjSum (t.disjSum u)).map (lmLabelEquiv k).toEmbedding).card = _
    simp
  simp only [lm_subset_sum, hcard]
  change (∑ s : Finset (Fin k), ∑ t : Finset (Fin k), ∑ u : Finset (Fin k),
    f s.card t.card u.card) = _
  rw [sum_by_subset_card (fun i => ∑ t : Finset (Fin k), ∑ u : Finset (Fin k), f i t.card u.card)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_by_subset_card (fun j => ∑ u : Finset (Fin k), f i j u.card), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_by_subset_card (fun l => f i j l), Finset.mul_sum, Finset.mul_sum]

private theorem lmBinomialMean_cast (k : ℕ) (p a b : ℚ) :
    (↑(lmBinomialMean k p a b) : ℝ) = lmBinomialMean k (p : ℝ) (a : ℝ) (b : ℝ) := by
  simp only [lmBinomialMean, Rat.cast_sum, Rat.cast_mul, Rat.cast_max, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_zero]

set_option maxHeartbeats 0 in
private theorem lmSixBinomial : lmBinomialMean 6 (4 / 18 : ℚ) (-6 / 18) (-1 / 18) =
    786629 / 3675672 := by
  unfold lmBinomialMean
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem lmEightBinomial : lmBinomialMean 8 (6 / 26 : ℚ) (-8 / 26) (-1 / 26) =
    354313811 / 1242945990 := by
  unfold lmBinomialMean
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Exact LM comparison peak mean at six bins, excluding all event terms. -/
theorem lm_six_peak_mean : peakFunctional id (lmComparisonWord 6 (4 / 18) (-6 / 18) (-1 / 18)) =
    786629 / 3675672 := by
  rw [lmComparison_peak_mean_eq_binomial]
  have h := lmBinomialMean_cast 6 (4 / 18) (-6 / 18) (-1 / 18)
  rw [lmSixBinomial] at h
  norm_num at h ⊢
  exact h.symm

/-- Exact LM comparison peak mean at eight bins, excluding all event terms. -/
theorem lm_eight_peak_mean : peakFunctional id (lmComparisonWord 8 (6 / 26) (-8 / 26) (-1 / 26)) =
    354313811 / 1242945990 := by
  rw [lmComparison_peak_mean_eq_binomial]
  have h := lmBinomialMean_cast 8 (6 / 26) (-8 / 26) (-1 / 26)
  rw [lmEightBinomial] at h
  norm_num at h ⊢
  exact h.symm

/-- Actual full-price six-bin peak bound, with no E1 or E2 terms. -/
theorem full_six_peak_mean_le (I : Instance) (hk : opt I = 6)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ)) :
    permMean I (fun π => maxPrefix I π (1 / 3) (4 / 3)) ≤ 786629 / 3675672 := by
  have h := full_peak_four_thirds I hfull monotone_id (convexOn_id convex_univ)
  exact h.trans_eq ((congrArg (fun k =>
    peakFunctional id (lmComparisonWord k (4 / 18) (-6 / 18) (-1 / 18))) hk).trans lm_six_peak_mean)

/-- Actual full-price eight-bin peak bound, with no E8 term. -/
theorem full_eight_peak_mean_le (I : Instance) (hk : opt I = 8)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ)) :
    permMean I (fun π => maxPrefix I π (1 / 3) (18 / 13)) ≤ 354313811 / 1242945990 := by
  have h := full_peak_eighteen_thirteenths I hfull monotone_id (convexOn_id convex_univ)
  exact h.trans_eq ((congrArg (fun k =>
    peakFunctional id (lmComparisonWord k (6 / 26) (-8 / 26) (-1 / 26))) hk).trans lm_eight_peak_mean)

end BFAbsolute.Head
