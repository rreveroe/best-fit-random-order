import BFAbsolute.Head.DosaSgallWeight

namespace BFAbsolute.DosaSgall

open scoped BigOperators

/-- Positive low bonuses from one fixed offline row, as in Appendix E.3. -/
noncomputable def rowReserved {α : Type*} [DecidableEq α]
    (s : α → ℝ) (d₀ f₁ : Option α) (A : Finset α) : Finset α := by
  classical
  exact A.filter (fun a => 0 < modifiedBonus s d₀ f₁ a ∧ modifiedBonus s d₀ f₁ a ≤ 1 / 10)

private theorem nonH_bonus_le {α : Type*} [DecidableEq α] (s : α → ℝ) (d₀ f₁ : Option α) (a : α)
    (h : ¬ IsHItem s d₀ f₁ a) : modifiedBonus s d₀ f₁ a ≤ 1 / 10 := by
  unfold modifiedBonus
  rw [if_neg (fun hd => h (Or.inl hd))]
  split_ifs with hf hh
  · exact le_rfl
  · exact (h (Or.inr ⟨hh, hf⟩)).elim
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem nonH_bonus_affine {α : Type*} [DecidableEq α] (s : α → ℝ) (d₀ f₁ : Option α) (a : α)
    (hf : f₁ = some a → 1 / 2 < s a) (h : ¬ IsHItem s d₀ f₁ a)
    (hpos : 0 < modifiedBonus s d₀ f₁ a) : modifiedBonus s d₀ f₁ a ≤ (3 / 5 : ℝ) * (s a - 1 / 6) := by
  unfold modifiedBonus at hpos ⊢
  rw [if_neg (fun hd => h (Or.inl hd))] at hpos ⊢
  split_ifs at hpos ⊢ with he hfH
  · linarith only [hf he]
  · exact (h (Or.inr ⟨hfH, he⟩)).elim
  · unfold bonusFloor at hpos ⊢
    have hinner : 0 < min (1 / 10 : ℝ) (3 / 5 * (s a - 1 / 6)) := by
      rcases lt_max_iff.mp hpos with hzero | hpos
      · exact (lt_irrefl 0 hzero).elim
      · exact hpos
    rw [max_eq_right hinner.le]
    exact min_le_right _ _

/-- Offline part of E.1. A normalized feasible row containing exactly one
H-item costs at most 1.6 plus its reserved bonuses. If its weight is above
1.6, at most two labels contribute those bonuses. The row's selection and
exceptional status across BF bins are separate obligations. -/
theorem regular_residue_row_reserve {α : Type*} [DecidableEq α] (s : α → ℝ)
    (d₀ f₁ : Option α) (A : Finset α) (b : α) (hb : b ∈ A) (hbH : IsHItem s d₀ f₁ b)
    (hUnique : ∀ a ∈ A, IsHItem s d₀ f₁ a → a = b)
    (hPos : ∀ a ∈ A, 0 < s a) (hVol : ∑ a ∈ A, s a ≤ 1)
    (hd₀ : ∀ a, d₀ = some a → s a ≤ 1 / 2) (hf₁ : ∀ a, f₁ = some a → 1 / 2 < s a) :
    (∑ a ∈ A, itemWeight s d₀ f₁ a) ≤ 8 / 5 + ∑ a ∈ rowReserved s d₀ f₁ A, modifiedBonus s d₀ f₁ a ∧
    ((8 / 5 < ∑ a ∈ A, itemWeight s d₀ f₁ a) → (rowReserved s d₀ f₁ A).card ≤ 2) := by
  classical
  have hQ (a : α) (ha : a ∈ A.erase b) : ¬ IsHItem s d₀ f₁ a := by
    intro h
    exact (Finset.mem_erase.mp ha).1 (hUnique a (Finset.mem_of_mem_erase ha) h)
  have hBonPos (a : α) (ha : a ∈ A) : 0 ≤ modifiedBonus s d₀ f₁ a :=
    (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (hPos a ha).le)
  have hbbonus : 1 / 10 < modifiedBonus s d₀ f₁ b ∧ modifiedBonus s d₀ f₁ b ≤ 2 / 5 := by
    rcases hbH with hD | ⟨hH, hF⟩
    · unfold modifiedBonus
      rw [if_pos hD]
      constructor <;> linarith only [hPos b hb, hd₀ b hD]
    · by_cases hD : d₀ = some b
      · exact False.elim (not_lt_of_ge (hd₀ b hD) hH)
      · unfold modifiedBonus
        rw [if_neg hD, if_neg hF, if_pos hH]
        norm_num
  let E := rowReserved s d₀ f₁ A
  let W (a : α) := modifiedBonus s d₀ f₁ a
  have hE : E = (A.erase b).filter (fun a => W a ≠ 0) := by
    ext a
    unfold E rowReserved W
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hpos, hle⟩
      have hne : a ≠ b := by intro he; rw [he] at hle; exact (not_le_of_gt hbbonus.1) hle
      exact ⟨⟨hne, ha⟩, ne_of_gt hpos⟩
    · rintro ⟨⟨hne, ha⟩, hbne⟩
      exact ⟨ha, lt_of_le_of_ne (hBonPos a ha) hbne.symm,
        nonH_bonus_le s d₀ f₁ a (hQ a (Finset.mem_erase.mpr ⟨hne, ha⟩))⟩
  have hEV : E ⊆ A.erase b := by rw [hE]; exact Finset.filter_subset _ _
  have hW : (∑ a ∈ E, W a) = ∑ a ∈ A.erase b, W a := by
    rw [hE]
    exact Finset.sum_filter_ne_zero _
  have hwsum : (∑ a ∈ A, itemWeight s d₀ f₁ a) =
      (6 / 5 : ℝ) * (∑ a ∈ A, s a) + W b + ∑ a ∈ E, W a := by
    simp only [itemWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (6 / 5 : ℝ) * (∑ a ∈ A, s a) + (∑ a ∈ A, W a) = _
    rw [hW, ← Finset.sum_erase_add A W hb]
    ac_rfl
  refine ⟨?_, ?_⟩
  · rw [hwsum]
    linarith only [hVol, hbbonus.2]
  · intro hgt
    by_contra! hcard
    change 2 < E.card at hcard
    have hEsize : (∑ a ∈ E, s a) ≤ 1 - s b := by
      have hrest := Finset.sum_le_sum_of_subset_of_nonneg (f := s) hEV
        (fun a ha _ => (hPos a (Finset.mem_of_mem_erase ha)).le)
      have hsum := Finset.sum_erase_add A s hb
      linarith only [hrest, hsum, hVol]
    have hc : (3 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast (show 3 ≤ E.card by omega)
    have hsum := Finset.sum_le_sum (s := E) (fun a ha =>
      nonH_bonus_affine s d₀ f₁ a (hf₁ a) (hQ a (hEV ha)) (Finset.mem_filter.mp ha).2.1)
    change (∑ a ∈ E, W a) ≤ ∑ a ∈ E, (3 / 5 : ℝ) * (s a - 1 / 6) at hsum
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    rcases hbH with hD | ⟨hH, hF⟩
    · have hbval : W b = 2 / 5 - (3 / 5) * (1 / 2 - s b) := by
        unfold W modifiedBonus
        rw [if_pos hD]
      rw [hwsum, hbval] at hgt
      linarith only [hgt, hsum, hVol, hEsize, hc]
    · have hlo : (E.card : ℝ) * (1 / 6) ≤ ∑ a ∈ E, s a := by
        have h := Finset.sum_le_sum (s := E) (fun a ha =>
          show (1 / 6 : ℝ) ≤ s a from by
            have hpos : 0 < W a := (Finset.mem_filter.mp ha).2.1
            have haff := nonH_bonus_affine s d₀ f₁ a (hf₁ a) (hQ a (hEV ha)) hpos
            linarith only [hpos, haff])
        simpa only [Finset.sum_const, nsmul_eq_mul] using h
      linarith only [hlo, hc, hH, hEsize]

/-- A reserved set from one optimal row leaves two paid labels in a
normalized rank-two, rank-three or rank-four successor. The rank-two
avoidance premise is the parity obligation, not a consequence of cardinality. -/
theorem enough_paid_of_reserved_row {α β : Type*} [DecidableEq α]
    (p : α → β) (r : β) (R E : Finset α) (hErow : ∀ a ∈ E, p a = r)
    (hE : E.card ≤ 2) (hR : 2 ≤ R.card)
    (hTwo : R.card = 2 → Disjoint R E)
    (hThree : R.card = 3 → ∀ a ∈ R, ∀ b ∈ R, p a = p b → a = b) :
    2 ≤ (R \ E).card := by
  have hcard := Finset.card_sdiff_add_card_inter R E
  by_cases he₂ : R.card = 2
  · rw [Finset.disjoint_iff_inter_eq_empty.mp (hTwo he₂), Finset.card_empty, add_zero] at hcard
    omega
  · by_cases he₃ : R.card = 3
    · have hInt : (R ∩ E).card ≤ 1 := Finset.card_le_one.mpr (by
        intro a ha b hb
        obtain ⟨haR, haE⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbR, hbE⟩ := Finset.mem_inter.mp hb
        exact hThree he₃ a haR b hbR ((hErow a haE).trans (hErow b hbE).symm))
      omega
    · have hInt := Finset.card_le_card (show R ∩ E ⊆ E from Finset.inter_subset_right)
      omega

/-- E.3 algebra: reserving the same bonus from both sides gives the strict
tenth necessary for the integer upper bound. -/
theorem cap_of_regular_exception_row (b k : ℕ) (W reserve : ℝ)
    (hlo : (b : ℝ) - 1 / 5 + reserve < W)
    (hhi : W ≤ (17 / 10 : ℝ) * k - 1 / 10 + reserve) : b ≤ (17 * k) / 10 :=
  cap_of_strict_weight b k (W - reserve + 1 / 10) (by linarith only [hlo]) (by linarith only [hhi])

end BFAbsolute.DosaSgall
