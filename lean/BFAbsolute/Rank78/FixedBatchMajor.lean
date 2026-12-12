import BFAbsolute.Rank78.WeakMajorConvex
import BFAbsolute.Rank78.FixedBatchPadding

namespace BFAbsolute.Rank78

open Finset BFAbsolute.Head BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

/-- There are `p` positive positions, with an additional `d` on the first
13. The final `c` positions are negative; the first coordinate carries the
optional slack `ε`. -/
def fixedBatchDeck (n p c : ℕ) (d ε : ℝ) (i : Fin n) : ℝ :=
  (if (i : ℕ) < p then 2 else 0) + (if (i : ℕ) < 13 then d else 0) -
    (if n - c ≤ (i : ℕ) then 2 else 0) + (if (i : ℕ) = 0 then ε else 0)

abbrev fixedBatchSmall (n : ℕ) (ε : ℝ) : Fin n → ℝ := fixedBatchDeck n 91 86 1 ε
abbrev fixedBatchHigh (n : ℕ) : Fin n → ℝ := fixedBatchDeck n 85 91 2 0

private def fixedBatchPrefixValue (n p c : ℕ) (d ε : ℝ) (r : ℕ) : ℝ :=
  2 * ((min r p : ℕ) : ℝ) + d * ((min r 13 : ℕ) : ℝ) - 2 * ((r - (n - c) : ℕ) : ℝ) +
    (if r = 0 then 0 else ε)

private theorem cast_min_succ_sub (i p : ℕ) :
    ((min (i + 1) p : ℕ) : ℝ) - (min i p : ℕ) = if i < p then 1 else 0 := by
  by_cases h : i < p
  · rw [min_eq_left (show i + 1 ≤ p by omega), min_eq_left h.le, if_pos h]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · rw [min_eq_right (show p ≤ i + 1 by omega), min_eq_right (show p ≤ i by omega),
      if_neg h, sub_self]

private theorem cast_tsub_succ_sub (i q : ℕ) :
    (((i + 1) - q : ℕ) : ℝ) - (i - q : ℕ) = if q ≤ i then 1 else 0 := by
  by_cases h : q ≤ i
  · rw [Nat.cast_sub (show q ≤ i + 1 by omega), Nat.cast_sub h, if_pos h]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · rw [Nat.sub_eq_zero_of_le (show i + 1 ≤ q by omega),
      Nat.sub_eq_zero_of_le (show i ≤ q by omega), if_neg h]
    simp

private theorem fixedBatchDeck_step (n p c : ℕ) (d ε : ℝ) (i : Fin n) :
    fixedBatchDeck n p c d ε i = fixedBatchPrefixValue n p c d ε ((i : ℕ) + 1) -
      fixedBatchPrefixValue n p c d ε i := by
  have h₁ := cast_min_succ_sub (i : ℕ) p
  have h₂ := cast_min_succ_sub (i : ℕ) 13
  have h₃ := cast_tsub_succ_sub (i : ℕ) (n - c)
  have h₄ : (if (i : ℕ) + 1 = 0 then 0 else ε) - (if (i : ℕ) = 0 then 0 else ε) =
      if (i : ℕ) = 0 then ε else 0 := by
    by_cases h : (i : ℕ) = 0 <;> simp [h]
  simp only [fixedBatchDeck, fixedBatchPrefixValue]
  have ha : (if (i : ℕ) < p then (2 : ℝ) else 0) = 2 * (if (i : ℕ) < p then 1 else 0) := by
    split_ifs <;> norm_num
  have hb : (if (i : ℕ) < 13 then d else 0) = d * (if (i : ℕ) < 13 then 1 else 0) := by
    split_ifs <;> simp
  have hc : (if n - c ≤ (i : ℕ) then (2 : ℝ) else 0) =
      2 * (if n - c ≤ (i : ℕ) then 1 else 0) := by
    split_ifs <;> norm_num
  rw [ha, hb, hc, ← h₁, ← h₂, ← h₃, ← h₄]
  ring

private theorem sum_fixedBatchDeck_prefix {n r : ℕ} (hr : r ≤ n) (p c : ℕ) (d ε : ℝ) :
    (∑ i ∈ rank78Prefix hr, fixedBatchDeck n p c d ε i) = fixedBatchPrefixValue n p c d ε r := by
  rw [rank78Prefix, sum_map]
  calc
    _ = ∑ i : Fin r, (fixedBatchPrefixValue n p c d ε ((i : ℕ) + 1) -
        fixedBatchPrefixValue n p c d ε i) := by
      refine sum_congr rfl fun i _ => ?_
      simpa only [Fin.coe_castLEEmb, Fin.coe_castLE] using
        fixedBatchDeck_step n p c d ε (Fin.castLEEmb hr i)
    _ = _ := by
      clear hr
      induction r with
      | zero => simp [fixedBatchPrefixValue]
      | succ r ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.coe_castSucc, Fin.val_last]
          rw [ih]
          ring

/-- The small comparator dominates from bounds on arbitrary subsets; no
sorting of `x` is required. All cardinality expressions in bounds are real. -/
theorem fixedBatchSmall_weakMajor {n : ℕ} (hn : 177 ≤ n) {x : Fin n → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 3 * (S.card : ℝ))
    (h₂ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 2 * (S.card : ℝ) + 13)
    (h₃ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 195)
    (h₄ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 23 + ε + 2 * ((n : ℝ) - S.card)) :
    rank78WeakMajorized x (fixedBatchSmall n ε) := by
  intro S hS
  change _ ≤ ∑ i ∈ rank78Prefix hS, fixedBatchDeck n 91 86 1 ε i
  rw [sum_fixedBatchDeck_prefix]
  have hzero : 0 ≤ (if S.card = 0 then 0 else ε) := by split_ifs <;> linarith
  by_cases h13 : S.card ≤ 13
  · have hz : S.card - (n - 86) = 0 := by omega
    simp only [fixedBatchPrefixValue, min_eq_left (show S.card ≤ 91 by omega),
      min_eq_left h13, hz, Nat.cast_zero]
    linarith [h₁ S]
  by_cases h91 : S.card ≤ 91
  · have hz : S.card - (n - 86) = 0 := by omega
    simp only [fixedBatchPrefixValue, min_eq_left h91,
      min_eq_right (show 13 ≤ S.card by omega), hz, Nat.cast_zero,
      if_neg (show S.card ≠ 0 by omega)]
    norm_num
    linarith [h₂ S]
  have h0 : S.card ≠ 0 := by omega
  simp only [fixedBatchPrefixValue, min_eq_right (show 91 ≤ S.card by omega),
    min_eq_right (show 13 ≤ S.card by omega), if_neg h0]
  by_cases ht : S.card ≤ n - 86
  · rw [Nat.sub_eq_zero_of_le ht]
    norm_num
    linarith [h₃ S]
  · rw [Nat.cast_sub (show n - 86 ≤ S.card by omega), Nat.cast_sub (show 86 ≤ n by omega)]
    norm_num
    linarith [h₄ S]

/-- The common middle/large comparator dominates from the corresponding
four arbitrary-subset bounds. -/
theorem fixedBatchHigh_weakMajor {n : ℕ} (hn : 176 ≤ n) {x : Fin n → ℝ}
    (h₁ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 4 * (S.card : ℝ))
    (h₂ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 2 * (S.card : ℝ) + 26)
    (h₃ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 196)
    (h₄ : ∀ S : Finset (Fin n), (∑ i ∈ S, x i) ≤ 14 + 2 * ((n : ℝ) - S.card)) :
    rank78WeakMajorized x (fixedBatchHigh n) := by
  intro S hS
  change _ ≤ ∑ i ∈ rank78Prefix hS, fixedBatchDeck n 85 91 2 0 i
  rw [sum_fixedBatchDeck_prefix]
  simp only [fixedBatchPrefixValue, ite_self, add_zero]
  by_cases h13 : S.card ≤ 13
  · have hz : S.card - (n - 91) = 0 := by omega
    simp only [min_eq_left (show S.card ≤ 85 by omega), min_eq_left h13, hz, Nat.cast_zero]
    linarith [h₁ S]
  by_cases h85 : S.card ≤ 85
  · have hz : S.card - (n - 91) = 0 := by omega
    simp only [min_eq_left h85, min_eq_right (show 13 ≤ S.card by omega), hz, Nat.cast_zero]
    norm_num
    linarith [h₂ S]
  simp only [min_eq_right (show 85 ≤ S.card by omega), min_eq_right (show 13 ≤ S.card by omega)]
  by_cases ht : S.card ≤ n - 91
  · rw [Nat.sub_eq_zero_of_le ht]
    norm_num
    linarith [h₃ S]
  · rw [Nat.cast_sub (show n - 91 ≤ S.card by omega), Nat.cast_sub (show 91 ≤ n by omega)]
    norm_num
    linarith [h₄ S]

private theorem permPeak_le_add_of_nonneg_bump {n : ℕ} {x y : Fin n → ℝ} (ε : ℝ)
    (hnonneg : ∀ i, 0 ≤ x i - y i) (hsum : (∑ i, (x i - y i)) ≤ ε)
    (σ : Equiv.Perm (Fin n)) : permPeak x σ ≤ permPeak y σ + ε := by
  unfold permPeak at *
  apply Finset.sup'_le _ _ _
  intro t ht
  have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hy := height_le_peak (wordStep (fun j => y (σ j))) ht'
  rw [height_wordStep_eq_sum_cast _ ht'] at hy ⊢
  let g : Fin n → ℝ := fun i => x (σ i) - y (σ i)
  have he : (∑ j : Fin t, (x (σ (j.castLE ht')) - y (σ (j.castLE ht')))) =
      ∑ j ∈ rank78Prefix ht', g j := by
    rw [rank78Prefix, sum_map] <;> rfl
  have hg : (∑ j ∈ rank78Prefix ht', g j) ≤ ε := calc
    _ ≤ ∑ j : Fin n, g j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hnonneg (σ i))
    _ = ∑ i, (x i - y i) := Equiv.sum_comp σ (fun i => x i - y i)
    _ ≤ ε := hsum
  rw [← he, sum_sub_distrib] at hg
  linarith only [hg, hy]

/-- Transfer weak majorization to the mean permutation peak. -/
theorem fixedBatch_peak_le_of_weakMajor {n : ℕ} {x y : Fin n → ℝ}
    (h : rank78WeakMajorized x y) : peakFunctional id x ≤ peakFunctional id y := by
  refine monotone_symmetric_convex_le_of_rank78WeakMajorized h
    (peakFunctional_convex n monotone_id (convexOn_id convex_univ)) ?_ (peakFunctional_permute id)
  intro z w hzw
  unfold peakFunctional
  apply Finset.expect_le_expect
  intro σ _
  change permPeak z σ ≤ permPeak w σ
  unfold permPeak
  apply Finset.sup'_le _ _ _
  intro t ht
  have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hw := height_le_peak (wordStep (fun j => w (σ j))) ht'
  rw [height_wordStep_eq_sum_cast _ ht'] at hw ⊢
  exact (sum_le_sum fun i _ => hzw (σ (i.castLE ht'))).trans hw

/-- Raising the first coordinate costs at most the size of the bump. -/
theorem fixedBatchSmall_peak_le_add {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    peakFunctional id (fixedBatchSmall n ε) ≤ peakFunctional id (fixedBatchSmall n 0) + ε := by
  classical
  have hdiff (i : Fin n) : fixedBatchSmall n ε i - fixedBatchSmall n 0 i =
      if (i : ℕ) = 0 then ε else 0 := by
    by_cases hi : (i : ℕ) = 0 <;>
      simp only [fixedBatchSmall, fixedBatchDeck, hi, if_true, if_false, add_zero] <;> ring
  have hsum : (∑ i, (fixedBatchSmall n ε i - fixedBatchSmall n 0 i)) = ε := by
    let z : Fin n := ⟨0, hn⟩
    rw [sum_eq_single z]
    · simp [hdiff, z]
    · intro i _ hiz
      have hi : (i : ℕ) ≠ 0 := fun h => hiz (Fin.ext h)
      simp [hdiff, hi]
    · simp
  change (𝔼 σ : Equiv.Perm (Fin n), permPeak (fixedBatchSmall n ε) σ) ≤
    (𝔼 σ : Equiv.Perm (Fin n), permPeak (fixedBatchSmall n 0) σ) + ε
  calc
    _ ≤ 𝔼 σ : Equiv.Perm (Fin n), (permPeak (fixedBatchSmall n 0) σ + ε) := by
      apply Finset.expect_le_expect
      intro σ _
      exact permPeak_le_add_of_nonneg_bump ε
        (fun i => by rw [hdiff]; split_ifs <;> simp_all) hsum.le σ
    _ = _ := by rw [Finset.expect_add_distrib, Fintype.expect_const]

/-- The positive block stays in place; the negative block moves to the end.
The only unused coordinates are zero. -/
private theorem fixedBatchDeck_peak_pad (p c v : ℕ) (hp : 13 ≤ p) (d : ℝ) :
    peakFunctional id (fixedBatchDeck (p + c + v) p c d 0) =
      peakFunctional id (fixedBatchDeck (p + c) p c d 0) := by
  let e : Fin (p + c) ↪ Fin (p + c + v) :=
    { toFun := fun i => ⟨if (i : ℕ) < p then i.val else i.val + v, by
        have hi := i.isLt
        split_ifs <;> omega⟩
      inj' := by
        intro i j hij
        have h := congrArg Fin.val hij
        apply Fin.ext
        change (if (i : ℕ) < p then i.val else i.val + v) =
          (if (j : ℕ) < p then j.val else j.val + v) at h
        split_ifs at h <;> omega }
  apply peakFunctional_eq_of_zero_extension id e
  · intro i
    by_cases h : (i : ℕ) < p
    · have he : (e i : ℕ) = i.val := if_pos h
      have hn₁ : ¬ p + c + v - c ≤ (i : ℕ) := by omega
      have hn₂ : ¬ p + c - c ≤ (i : ℕ) := by omega
      simp only [fixedBatchDeck, he, if_neg hn₁, if_neg hn₂, ite_self]
    · have he : (e i : ℕ) = i.val + v := if_neg h
      have h₁ : ¬ (i : ℕ) + v < p := by omega
      have h₂ : ¬ (i : ℕ) + v < 13 := by omega
      have h₃ : ¬ (i : ℕ) < 13 := by omega
      have hn₁ : p + c + v - c ≤ (i : ℕ) + v := by omega
      have hn₂ : p + c - c ≤ (i : ℕ) := by omega
      simp only [fixedBatchDeck, he, if_neg h, if_neg h₁, if_neg h₂, if_neg h₃,
        if_pos hn₁, if_pos hn₂, ite_self]
  · intro j hj
    have hlo : ¬ (j : ℕ) < p := by
      intro h
      apply hj
      let i : Fin (p + c) := ⟨j.val, by omega⟩
      exact ⟨i, Fin.ext (if_pos h)⟩
    have hhi : ¬ p + c + v - c ≤ (j : ℕ) := by
      intro h
      apply hj
      have hjn := j.isLt
      let i : Fin (p + c) := ⟨j.val - v, by omega⟩
      have hi : ¬ (i : ℕ) < p := by dsimp [i]; omega
      refine ⟨i, Fin.ext ?_⟩
      change (if (i : ℕ) < p then i.val else i.val + v) = j.val
      rw [if_neg hi]
      dsimp [i] <;> omega
    have h13 : ¬ (j : ℕ) < 13 := by omega
    simp only [fixedBatchDeck, if_neg hlo, if_neg hhi, if_neg h13, ite_self, add_zero, sub_zero]

/-- Removing the zero plateau recovers the fixed 177-label deck. -/
theorem fixedBatchSmall_peak_eq {n : ℕ} (hn : 177 ≤ n) :
    peakFunctional id (fixedBatchSmall n 0) = peakFunctional id (fixedBatchSmall 177 0) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hn
  subst n
  exact fixedBatchDeck_peak_pad 91 86 v (by decide) 1

/-- Removing the zero plateau recovers the fixed 176-label deck. -/
theorem fixedBatchHigh_peak_eq {n : ℕ} (hn : 176 ≤ n) :
    peakFunctional id (fixedBatchHigh n) = peakFunctional id (fixedBatchHigh 176) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hn
  subst n
  exact fixedBatchDeck_peak_pad 85 91 v (by decide) 2

/-- Compare an ambient small-mode vector to the fixed small peak plus slack. -/
theorem fixedBatchSmall_peak_le {n : ℕ} (hn : 177 ≤ n) {x : Fin n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : rank78WeakMajorized x (fixedBatchSmall n ε)) :
    peakFunctional id x ≤ peakFunctional id (fixedBatchSmall 177 0) + ε := by
  have hb := fixedBatchSmall_peak_le_add (show 0 < n by omega) hε
  rw [fixedBatchSmall_peak_eq hn] at hb
  exact (fixedBatch_peak_le_of_weakMajor h).trans hb

/-- Compare an ambient middle/large-mode vector to the fixed high peak. -/
theorem fixedBatchHigh_peak_le {n : ℕ} (hn : 176 ≤ n) {x : Fin n → ℝ}
    (h : rank78WeakMajorized x (fixedBatchHigh n)) :
    peakFunctional id x ≤ peakFunctional id (fixedBatchHigh 176) :=
  (fixedBatch_peak_le_of_weakMajor h).trans_eq (fixedBatchHigh_peak_eq hn)

end

end BFAbsolute.Rank78
