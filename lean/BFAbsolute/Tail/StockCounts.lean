import BFAbsolute.Tail.Stock

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

private theorem core_eq_large_union_medium (I : Instance) (S : Finset (Label I)) :
    rowCore I S = rowLarge I S ∪ rowMedium I S := by
  ext a
  simp only [Finset.mem_union, mem_rowCore, mem_rowLarge, mem_rowMedium]
  unfold Medium
  constructor
  · rintro ⟨ha, h⟩
    exact (lt_or_ge (1 / 2 : ℝ) (I.size a)).elim (fun h' => Or.inl ⟨ha, h'⟩) (fun h' => Or.inr ⟨ha, h, h'⟩)
  · rintro (⟨ha, h⟩ | ⟨ha, h, _⟩)
    · exact ⟨ha, (by norm_num : (1 : ℝ) / 4 < 1 / 2).trans h⟩
    · exact ⟨ha, h⟩

theorem card_rowCore (I : Instance) (S : Finset (Label I)) :
    (rowCore I S).card = (rowLarge I S).card + (rowMedium I S).card := by
  have hd : Disjoint (rowLarge I S) (rowMedium I S) := by
    apply Finset.disjoint_left.mpr
    intro a hl hm
    exact (not_lt_of_ge (mem_rowMedium.mp hm).2.2) (mem_rowLarge.mp hl).2
  rw [core_eq_large_union_medium, Finset.card_union_of_disjoint hd]

private theorem core_indicator_le_units (x : ℝ) : (if 1 / 4 < x then (1 : ℕ) else 0) ≤ priceUnits (1 / 4) x := by
  by_cases h : 1 / 4 < x
  · rw [if_pos h, priceUnits, if_neg h.not_ge]
    split <;> omega
  · rw [if_neg h]
    exact Nat.zero_le _

private theorem card_filter_eq_sum {A : Type*} (S : Finset A) (P : A → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ a ∈ S, if P a then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const]
  simp

theorem row_core_count_le_three (I : Instance) (S : Finset (Label I)) (h : ∑ i ∈ S, I.size i ≤ 1) :
    (rowCore I S).card ≤ 3 := by
  rw [rowCore, card_filter_eq_sum]
  exact (Finset.sum_le_sum fun i _ => core_indicator_le_units (I.size i)).trans
    (row_units_le_three S I.size _ le_rfl (fun i _ => I.size_pos i) h)

private theorem row_large_card_le_one (I : Instance) (S : Finset (Label I)) (h : ∑ i ∈ S, I.size i ≤ 1) :
    (rowLarge I S).card ≤ 1 := by
  rw [rowLarge, card_filter_eq_sum]
  exact row_large_count_le_one S I.size (fun i _ => I.size_pos i) h

private theorem filtered_count_by_rows (I : Instance) (f : Assignment I)
    (P : Label I → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ j : Rows I, ((optRow f j).filter P).card := by
  have h := Finset.sum_fiberwise (Finset.univ.filter P) f (fun _ => (1 : ℕ))
  have he (j : Rows I) : ((Finset.univ.filter P).filter (fun a => f a = j)) = (optRow f j).filter P := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_optRow]
    exact and_comm
  simp only [he, Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at h
  exact h.symm

theorem core_count_by_rows {I : Instance} (f : Assignment I) :
    (coreLabels I).card = ∑ j : Rows I, (rowCore I (optRow f j)).card :=
  filtered_count_by_rows I f (fun i => 1 / 4 < I.size i)

theorem large_count_by_rows {I : Instance} (f : Assignment I) :
    (largeLabels I).card = ∑ j : Rows I, (rowLarge I (optRow f j)).card :=
  filtered_count_by_rows I f (fun i => 1 / 2 < I.size i)

theorem lt_count_le_opt {I : Instance} (f : Assignment I) : (ltRows f).card ≤ opt I := by
  have h := Finset.card_le_card (Finset.subset_univ (ltRows f))
  simpa using h

theorem full_stock_rows {I : Instance} (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1) :
    (opt I : ℝ) - 2 * deficit I ≤ ((ltRows f).card : ℝ) + ((tttRows f).card : ℝ) := by
  have he : ((fullRows f).card : ℝ) = ((ltRows f).card : ℝ) + ((tttRows f).card : ℝ) := by
    exact_mod_cast (full_rows_partition f).2.symm
  rw [← he]
  exact full_rows_enough I f hf

private theorem indicator_sum {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) (c : ℕ) :
    (∑ j : A, if j ∈ S then c else 0) = S.card * c := by
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter fun j : A => j ∈ S) = S := by ext; simp
  rw [he, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Two and three cores per full LT/TTT row; at most three in every row.
There is at most one large per row, and none in a TTT row. -/
theorem stock_population_counts {I : Instance} (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1) :
    2 * (ltRows f).card + 3 * (tttRows f).card ≤ (coreLabels I).card ∧
    (coreLabels I).card + (ltRows f).card ≤ 3 * opt I ∧
    (largeLabels I).card + (tttRows f).card ≤ opt I := by
  let C (j : Rows I) := (rowCore I (optRow f j)).card
  let L (j : Rows I) := (rowLarge I (optRow f j)).card
  have hLT (j : Rows I) (hj : j ∈ ltRows f) : C j = 2 := by
    have h := lt_row_card f ⟨j, hj⟩
    dsimp only [C]
    rw [card_rowCore, h.1, h.2]
  have hTTT (j : Rows I) (hj : j ∈ tttRows f) : C j = 3 ∧ L j = 0 := by
    have h := ttt_row_card f ⟨j, hj⟩
    refine ⟨?_, h.1⟩
    dsimp only [C]
    rw [card_rowCore, h.1, h.2]
  have hmin : ∀ j : Rows I, (if j ∈ ltRows f then 2 else 0) + (if j ∈ tttRows f then 3 else 0) ≤ C j := by
    intro j
    by_cases h : j ∈ ltRows f
    · have hn : j ∉ tttRows f := Finset.disjoint_left.mp (full_rows_partition f).1 h
      simp [h, hn, hLT j h]
    · by_cases h' : j ∈ tttRows f
      · simp [h, h', (hTTT j h').1]
      · simp [h, h']
  have hmax : ∀ j : Rows I, C j + (if j ∈ ltRows f then 1 else 0) ≤ 3 := by
    intro j
    by_cases h : j ∈ ltRows f
    · simp [h, hLT j h]
    · simpa only [if_neg h, Nat.add_zero] using row_core_count_le_three I (optRow f j) (hf j)
  have hlarge : ∀ j : Rows I, L j + (if j ∈ tttRows f then 1 else 0) ≤ 1 := by
    intro j
    by_cases h : j ∈ tttRows f
    · simp [h, (hTTT j h).2]
    · simpa only [if_neg h, Nat.add_zero] using row_large_card_le_one I (optRow f j) (hf j)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hmin j)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hmax j)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlarge j)
  simp only [Finset.sum_add_distrib, indicator_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_id, Nat.mul_one]
    at h₁ h₂ h₃
  rw [core_count_by_rows f, large_count_by_rows f]
  change 2 * (ltRows f).card + 3 * (tttRows f).card ≤ (∑ j, C j) ∧
    (∑ j, C j) + (ltRows f).card ≤ 3 * opt I ∧ (∑ j, L j) + (tttRows f).card ≤ opt I
  omega

end BFAbsolute.Tail
