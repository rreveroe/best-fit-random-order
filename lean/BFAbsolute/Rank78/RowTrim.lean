import BFAbsolute.Prefix.RowFill

namespace BFAbsolute.Rank78

open BFAbsolute.Prefix BFAbsolute.Cut

noncomputable section

/-- `b` is the completed-volume row, including its nonnegative virtual fill.
Remove only positive mass from its original coordinates. Any unsatisfied
portion of the debit is represented by the one new coordinate `none`. -/
def trimmed {α : Type*} [Fintype α] (b : α → ℝ) (d : ℝ) : Option α → ℝ
  | some a => b a - rowDebit Finset.univ b d a
  | none => min (∑ a, Prefix.posPart (b a)) d - d

theorem signed_parts (x : ℝ) : Prefix.posPart x - Prefix.negPart x = x := by
  unfold Prefix.posPart Prefix.negPart
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

theorem sum_signed_parts {α : Type*} [Fintype α] (b : α → ℝ) :
    (∑ a, Prefix.posPart (b a)) - (∑ a, Prefix.negPart (b a)) = ∑ a, b a := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => signed_parts (b a)

private theorem debit_le_posPart {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ}
    (hd : 0 ≤ d) (i : α) : rowDebit Finset.univ b d i ≤ Prefix.posPart (b i) := by
  unfold rowDebit
  have hM : 0 ≤ ∑ a, Prefix.posPart (b a) := Finset.sum_nonneg fun _ _ => le_max_right _ _
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right
    (removalFraction_bounds hM hd).2 (le_max_right (b i) 0))

theorem trimmed_some_le {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ} (hd : 0 ≤ d) (i : α) :
    trimmed b d (some i) ≤ b i := by
  exact sub_le_self _ (rowDebit_nonneg _ _ hd _)

theorem trimmed_some_ge_min {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ} (hd : 0 ≤ d) (i : α) :
    min (b i) 0 ≤ trimmed b d (some i) := by
  have h := debit_le_posPart b hd i
  change min (b i) 0 ≤ b i - rowDebit Finset.univ b d i
  rcases le_total (b i) 0 with hb | hb
  · rw [min_eq_left hb]
    rw [Prefix.posPart, max_eq_right hb] at h
    linarith only [h]
  · rw [min_eq_right hb]
    rw [Prefix.posPart, max_eq_left hb] at h
    linarith only [h]

theorem posPart_trimmed_some {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ} (hd : 0 ≤ d) (i : α) :
    Prefix.posPart (trimmed b d (some i)) = Prefix.posPart (b i) - rowDebit Finset.univ b d i := by
  have h := debit_le_posPart b hd i
  have h₀ := rowDebit_nonneg Finset.univ b hd i
  change max (b i - rowDebit Finset.univ b d i) 0 = _
  rcases le_total (b i) 0 with hb | hb
  · rw [Prefix.posPart, max_eq_right hb] at h ⊢
    have he : rowDebit Finset.univ b d i = 0 := le_antisymm h h₀
    rw [he, sub_zero, sub_zero, max_eq_right hb]
  · rw [Prefix.posPart, max_eq_left hb] at h ⊢
    rw [max_eq_left (sub_nonneg.mpr h)]

/-- Exact sum and exact remaining positive mass; this is not a comparison of
squared weights or a sign assumption on the augmented weights. -/
theorem sum_trimmed {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ i : Option α, trimmed b d i) = (∑ i, b i) - d := by
  rw [Fintype.sum_option]
  change min (∑ i, Prefix.posPart (b i)) d - d + (∑ i, (b i - rowDebit Finset.univ b d i)) = _
  rw [Finset.sum_sub_distrib, rowDebit_sum _ _ hd]
  ring

theorem sum_posPart_trimmed {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ i : Option α, Prefix.posPart (trimmed b d i)) = Prefix.posPart ((∑ i, Prefix.posPart (b i)) - d) := by
  rw [Fintype.sum_option]
  have hz : Prefix.posPart (trimmed b d none) = 0 := max_eq_right (sub_nonpos.mpr (min_le_right _ _))
  rw [hz, zero_add]
  simp only [posPart_trimmed_some b hd, Finset.sum_sub_distrib, rowDebit_sum _ _ hd]
  rcases le_total (∑ i, Prefix.posPart (b i)) d with h | h
  · rw [min_eq_left h, sub_self, Prefix.posPart, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, Prefix.posPart, max_eq_left (sub_nonneg.mpr h)]

/-- A cutoff can include or exclude the extra negative coordinate. The
cumulative debit over any subset never exceeds the row debit budget. -/
theorem trimmed_subset_bill {α : Type*} [Fintype α] (b : α → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (S : Finset α) (charged : Bool) :
    ∑ i ∈ S, b i ≤ (∑ i ∈ S, trimmed b d (some i)) +
      (if charged then trimmed b d none else 0) + d := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := rowDebit Finset.univ b d)
    (Finset.subset_univ S) (fun i _ _ => rowDebit_nonneg _ _ hd i)
  rw [rowDebit_sum _ _ hd] at hs
  have he : (∑ i ∈ S, trimmed b d (some i)) = (∑ i ∈ S, b i) - ∑ i ∈ S, rowDebit Finset.univ b d i := by
    simp only [trimmed, Finset.sum_sub_distrib]
  rw [he]
  cases charged
  · simp only [Bool.false_eq_true, if_false]
    linarith only [hs, min_le_right (∑ i, Prefix.posPart (b i)) d]
  · simp only [if_true, trimmed]
    linarith only [hs]

/-- Row normalization in six-box units. If `g` is zero and `r` is a retained
price deficit, this also records the two masses needed by the early-peak
comparators. The extra negative coordinate is always in `[-1,0]`. -/
theorem trimmed_row_profile {α : Type*} [Fintype α] (b : α → ℝ) (δ r g : ℝ)
    (hr : 0 ≤ r) (hδ : r ≤ δ) (hg : 0 ≤ g)
    (hsum : ∑ i, b i = -1 + 3*δ + g)
    (hb : ∀ i, -2 ≤ b i ∧ b i ≤ 2) :
    let d := 3*(δ-r)
    (∀ i, -2 ≤ trimmed b d i ∧ trimmed b d i ≤ 2) ∧
    (-1 ≤ trimmed b d none ∧ trimmed b d none ≤ 0) ∧
    (∑ i, trimmed b d i) = -1 + 3*r + g ∧
    (∑ i, Prefix.posPart (trimmed b d i)) = Prefix.posPart ((∑ i, Prefix.negPart (b i)) - 1 + 3*r + g) := by
  dsimp only
  let d := 3*(δ-r)
  have hd : 0 ≤ d := by dsimp [d]; linarith only [hδ]
  have hparts := sum_signed_parts b
  have hH : 0 ≤ ∑ i, Prefix.negPart (b i) := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hNone₀ : trimmed b d none ≤ 0 := sub_nonpos.mpr (min_le_right _ _)
  have hNone₁ : -1 ≤ trimmed b d none := by
    change -1 ≤ min (∑ i, Prefix.posPart (b i)) d - d
    apply (le_sub_iff_add_le).2
    apply le_min
    · dsimp [d]
      linarith only [hr,hg,hparts,hH,hsum]
    · linarith
  refine ⟨?_,⟨hNone₁,hNone₀⟩,?_,?_⟩
  · intro i
    cases i with
    | none => exact ⟨(by norm_num : (-2:ℝ) ≤ -1).trans hNone₁, hNone₀.trans (by norm_num)⟩
    | some a => exact ⟨(le_min (hb a).1 (by norm_num)).trans (trimmed_some_ge_min b hd a),
        (trimmed_some_le b hd a).trans (hb a).2⟩
  · rw [sum_trimmed b hd, hsum]
    dsimp [d]
    ring
  · rw [sum_posPart_trimmed b hd]
    congr 1
    dsimp [d]
    linarith only [hparts,hsum]

end

end BFAbsolute.Rank78
