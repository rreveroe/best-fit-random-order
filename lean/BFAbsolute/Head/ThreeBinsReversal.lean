import BFAbsolute.Head.ThreeBinsSix

/-! The positional reversal branch of EXT-3. -/

namespace BFAbsolute.ThreeBins

open BFShared
open scoped BigOperators

noncomputable section

/-- Reverse arrival positions, not the fixed item labels. -/
def reverseOrder {I : Instance} (π : Order I) : Order I := Fin.revPerm.trans π

@[simp] theorem reverseOrder_apply {I : Instance} (π : Order I) (j : Fin I.n) :
    reverseOrder π j = π j.rev := rfl

@[simp] theorem reverseOrder_reverse {I : Instance} (π : Order I) : reverseOrder (reverseOrder π) = π := by
  apply Equiv.ext
  intro j
  simp

private def orderReversal (I : Instance) : Order I ≃ Order I :=
  ⟨reverseOrder, reverseOrder, reverseOrder_reverse, reverseOrder_reverse⟩

private def reversedPositions (I : Instance) (t : ℕ) : Finset (Fin I.n) :=
  (positions I t).map Fin.revPerm.toEmbedding

private theorem mem_positions_iff (I : Instance) (t : ℕ) (j : Fin I.n) :
    j ∈ positions I t ↔ j.val < t := by simp [positions]

private theorem mem_reversedPositions (I : Instance) (t : ℕ) (j : Fin I.n) :
    j ∈ reversedPositions I t ↔ j.rev.val < t := by
  rw [reversedPositions, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change a.rev = j at he
    rw [← he, Fin.rev_rev]
    exact (mem_positions_iff I t a).mp ha
  · intro h
    exact ⟨j.rev, (mem_positions_iff I t j.rev).mpr h, Fin.rev_rev j⟩

private theorem reverse_prefix_volume (I : Instance) (π : Order I) {t : ℕ} (ht : t ≤ I.n) :
    (stateAfter I (reverseOrder π) t).sum = ∑ j ∈ reversedPositions I t, I.size (π j) := by
  rw [prefix_volume I _ ht, reversedPositions, Finset.sum_map]
  rfl

/-- Two non-overlapping end segments never exceed total volume. -/
private theorem opposing_prefix_le_volume (I : Instance) (π : Order I) {t u : ℕ}
    (htu : t + u ≤ I.n) :
    (stateAfter I π t).sum + (stateAfter I (reverseOrder π) u).sum ≤ volume I := by
  have hd : Disjoint (positions I t) (reversedPositions I u) := Finset.disjoint_left.mpr (by
    intro j ht hu
    have h1 := (mem_positions_iff I t j).mp ht
    have h2 := (mem_reversedPositions I u j).mp hu
    rw [Fin.val_rev] at h2
    have := j.isLt
    omega)
  rw [prefix_volume I π (by omega), reverse_prefix_volume I π (by omega), ← Finset.sum_union hd]
  calc
    _ ≤ ∑ j : Fin I.n, I.size (π j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (I.size_pos _).le)
    _ = _ := Equiv.sum_comp π I.size

private structure FiveOpeners (I : Instance) (π : Order I) where
  third : Fin I.n
  fourth : Fin I.n
  fifth : Fin I.n
  hthird : Opens I π third 2
  hfourth : Opens I π fourth 3
  hfifth : Opens I π fifth 4

private theorem five_openers (I : Instance) (π : Order I) (h : 5 ≤ bins I π) : Nonempty (FiveOpeners I π) := by
  change 5 ≤ (stateAfter I π I.n).length at h
  obtain ⟨a, _, ha⟩ := opened_at I π le_rfl (show 2 < (stateAfter I π I.n).length by omega)
  obtain ⟨b, _, hb⟩ := opened_at I π le_rfl (show 3 < (stateAfter I π I.n).length by omega)
  obtain ⟨c, _, hc⟩ := opened_at I π le_rfl (show 4 < (stateAfter I π I.n).length by omega)
  exact ⟨⟨a, b, c, ha, hb, hc⟩⟩

private theorem third_before_fourth (I : Instance) (π : Order I) (F : FiveOpeners I π) :
    F.third.val < F.fourth.val := opens_order I π F.hthird F.hfourth (by decide)

private theorem fourth_before_fifth (I : Instance) (π : Order I) (F : FiveOpeners I π) :
    F.fourth.val < F.fifth.val := opens_order I π F.hfourth F.hfifth (by decide)

private theorem through_third_gt (I : Instance) (π : Order I) (F : FiveOpeners I π) :
    (3 : ℝ) / 2 < (stateAfter I π (F.third.val + 1)).sum :=
  three_load_gt_midpoint I π (Nat.succ_le_of_lt F.third.isLt) (opens_length I π F.hthird)

private theorem before_fourth_gt (I : Instance) (π : Order I) (F : FiveOpeners I π) :
    (3 : ℝ) / 2 < (stateAfter I π F.fourth.val).sum :=
  three_load_gt_midpoint I π F.fourth.isLt.le F.hfourth.1

private theorem rev_lt_rev_of_lt {n : ℕ} {a b : Fin n} (h : a.val < b.val) : b.rev.val < a.rev.val := by
  simp only [Fin.val_rev]
  have := b.isLt
  have := a.isLt
  omega

/-- The two fourth openers lie on strict opposite sides of the volume midpoint.
    This expresses the separation in the original position clock. -/
theorem fourth_openers_separated (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {x r : Fin I.n} (hx : Opens I π x 3) (hr : Opens I (reverseOrder π) r 3) :
    r.rev.val < x.val := by
  by_contra! h
  rw [Fin.val_rev] at h
  have h1 := three_load_gt_midpoint I π x.isLt.le hx.1
  have h2 := three_load_gt_midpoint I (reverseOrder π) r.isLt.le hr.1
  have hb := opposing_prefix_le_volume I π (t := x.val) (u := r.val) (by have := r.isLt; omega)
  linarith only [h1, h2, hb, hv]

private theorem third_position_bounds (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) :
    R.fourth.rev.val < F.third.val ∧ R.third.rev.val < F.fourth.val ∧ R.third.rev.val ≤ F.third.val := by
  have hr := before_fourth_gt I _ R
  have hf := before_fourth_gt I _ F
  have htr := through_third_gt I _ R
  have htf := through_third_gt I _ F
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    rw [Fin.val_rev] at h
    have hb := opposing_prefix_le_volume I π (t := F.third.val + 1) (u := R.fourth.val)
      (by have := R.fourth.isLt; omega)
    linarith only [htf, hr, hb, hv]
  · by_contra! h
    rw [Fin.val_rev] at h
    have hb := opposing_prefix_le_volume I π (t := F.fourth.val) (u := R.third.val + 1)
      (by have := R.third.isLt; omega)
    linarith only [hf, htr, hb, hv]
  · by_contra! h
    rw [Fin.val_rev] at h
    have hb := opposing_prefix_le_volume I π (t := F.third.val + 1) (u := R.third.val + 1)
      (by have := R.third.isLt; omega)
    linarith only [htf, htr, hb, hv]

private theorem endpoint_pairs (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) :
    R.fifth.rev.val < R.fourth.rev.val ∧ R.fourth.rev.val < F.fourth.val ∧ F.fourth.val < F.fifth.val :=
  ⟨rev_lt_rev_of_lt (fourth_before_fifth I _ R), fourth_openers_separated I π hv F.hfourth R.hfourth,
    fourth_before_fifth I _ F⟩

/-- Any double-five run has at least four distinct non-small labels, two from
    each side of the volume midpoint. -/
theorem four_nonSmall_of_double_five (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (hf : 5 ≤ bins I π) (hr : 5 ≤ bins I (reverseOrder π)) : 4 ≤ (nonSmall I).card := by
  classical
  obtain ⟨F⟩ := five_openers I π hf
  obtain ⟨R⟩ := five_openers I _ hr
  obtain ⟨h01, h12, h23⟩ := endpoint_pairs I π hv F R
  obtain ⟨hf4, hf5⟩ := fourth_fifth_non_small I π hv F.hfourth F.hfifth
  obtain ⟨hr4, hr5⟩ := fourth_fifth_non_small I _ hv R.hfourth R.hfifth
  let a := π R.fifth.rev
  let b := π R.fourth.rev
  let c := π F.fourth
  let d := π F.fifth
  have hn (j k : Fin I.n) (hj : j.val < k.val) : π j ≠ π k :=
    fun he => (Nat.ne_of_lt hj) (congrArg Fin.val (π.injective he))
  have hab : a ≠ b := hn _ _ h01
  have hac : a ≠ c := hn _ _ (h01.trans h12)
  have had : a ≠ d := hn _ _ (h01.trans (h12.trans h23))
  have hbc : b ≠ c := hn _ _ h12
  have hbd : b ≠ d := hn _ _ (h12.trans h23)
  have hcd : c ≠ d := hn _ _ h23
  let S : Finset (Label I) := {a, b, c, d}
  have hS : S ⊆ nonSmall I := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact (mem_nonSmall I _).mpr hr5
    · exact (mem_nonSmall I _).mpr hr4
    · exact (mem_nonSmall I _).mpr hf4
    · exact (mem_nonSmall I _).mpr hf5
  have hc := Finset.card_le_card hS
  simpa [S, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd] using hc

/-- Reverse pairing in the actual uniform mean. -/
theorem expectedBins_le_nine_halves_of_no_double_five (I : Instance) (hv : volume I ≤ 3)
    (h : ∀ π : Order I, ¬ (5 ≤ bins I π ∧ 5 ≤ bins I (reverseOrder π))) :
    expectedBins I ≤ (9 / 2 : ℝ) := by
  classical
  have hp (π : Order I) : (bins I π : ℝ) + bins I (reverseOrder π) ≤ 9 := by
    have hf := bins_le_five I π hv
    have hr := bins_le_five I (reverseOrder π) hv
    have hh := h π
    exact_mod_cast (show bins I π + bins I (reverseOrder π) ≤ 9 by omega)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Order I))) (fun π _ => hp π)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
  have he : (∑ π : Order I, (bins I (reverseOrder π) : ℝ)) = ∑ π : Order I, (bins I π : ℝ) :=
    Equiv.sum_comp (orderReversal I) (fun π => (bins I π : ℝ))
  rw [he] at hs
  unfold expectedBins permMean
  exact (div_le_iff₀ (perm_card_pos I)).2 (by linarith only [hs])

/-- EXT-3 for a stock of at most three non-small labels. -/
theorem expectedBins_le_of_at_most_three (I : Instance) (hv : volume I ≤ 3)
    (hc : (nonSmall I).card ≤ 3) : expectedBins I ≤ (9 / 2 : ℝ) := by
  apply expectedBins_le_nine_halves_of_no_double_five I hv
  rintro π ⟨hf, hr⟩
  have hh := four_nonSmall_of_double_five I π hv hf hr
  omega

private theorem sum_union_le_volume (I : Instance) (π : Order I) (S : Finset (Fin I.n)) :
    ∑ j ∈ S, I.size (π j) ≤ volume I := by
  calc
    _ ≤ ∑ j : Fin I.n, I.size (π j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (I.size_pos _).le)
    _ = _ := Equiv.sum_comp π I.size

private theorem third_refusal_cost (I : Instance) (π : Order I) {j : Fin I.n} (h : Opens I π j 2) :
    2 * (1 - I.size (π j)) < (stateAfter I π j.val).sum := by
  have h0 := opens_refuses I π h (b := 0) (by decide)
  have h1 := opens_refuses I π h (b := 1) (by decide)
  have hs := sum_load_at _ h.1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hs
  linarith only [h0, h1, hs]

/-- An item that opens the third bin in both directions must be non-small:
    the two strict refusal prefixes are disjoint and exclude the item itself. -/
theorem common_third_nonSmall (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {j : Fin I.n} (hf : Opens I π j 2) (hr : Opens I (reverseOrder π) j.rev 2) :
    1 / 3 < I.size (π j) := by
  classical
  let A := positions I j.val
  let B := reversedPositions I j.rev.val
  have hab : Disjoint A B := Finset.disjoint_left.mpr (by
    intro k hk1 hk2
    have h1 := (mem_positions_iff I j.val k).mp hk1
    have h2 := (mem_reversedPositions I j.rev.val k).mp hk2
    exact (Nat.not_lt_of_ge (rev_lt_rev_of_lt h1).le) h2)
  have hnot : j ∉ A ∪ B := by simp [A, B, mem_positions_iff, mem_reversedPositions]
  have hall := sum_union_le_volume I π (insert j (A ∪ B))
  rw [Finset.sum_insert hnot, Finset.sum_union hab] at hall
  change I.size (π j) + ((∑ i ∈ positions I j.val, I.size (π i)) +
    (∑ i ∈ reversedPositions I j.rev.val, I.size (π i))) ≤ volume I at hall
  rw [← prefix_volume I π j.isLt.le, ← reverse_prefix_volume I π j.rev.isLt.le] at hall
  have h1 := third_refusal_cost I π hf
  have h2 := third_refusal_cost I (reverseOrder π) hr
  simp only [reverseOrder_apply, Fin.rev_rev] at h2
  linarith only [h1, h2, hall, hv]

private def endPositions {I : Instance} {π : Order I} (F : FiveOpeners I π)
    (R : FiveOpeners I (reverseOrder π)) : Finset (Fin I.n) :=
  {R.fifth.rev, R.fourth.rev, F.fourth, F.fifth}

private theorem ends_ne {I : Instance} {π : Order I} (hv : volume I ≤ 3) (F : FiveOpeners I π)
    (R : FiveOpeners I (reverseOrder π)) :
    R.fifth.rev ≠ R.fourth.rev ∧ R.fifth.rev ≠ F.fourth ∧ R.fifth.rev ≠ F.fifth ∧
    R.fourth.rev ≠ F.fourth ∧ R.fourth.rev ≠ F.fifth ∧ F.fourth ≠ F.fifth := by
  obtain ⟨h01, h12, h23⟩ := endpoint_pairs I π hv F R
  exact ⟨Fin.ne_of_lt h01, Fin.ne_of_lt (h01.trans h12), Fin.ne_of_lt (h01.trans (h12.trans h23)),
    Fin.ne_of_lt h12, Fin.ne_of_lt (h12.trans h23), Fin.ne_of_lt h23⟩

private theorem endPositions_card {I : Instance} {π : Order I} (hv : volume I ≤ 3) (F : FiveOpeners I π)
    (R : FiveOpeners I (reverseOrder π)) : (endPositions F R).card = 4 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := ends_ne hv F R
  simp [endPositions, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]

private def thirdReceipts (I : Instance) (π : Order I) : Finset (Fin I.n) := receipts I π I.n 2

private def reversedThirdReceipts (I : Instance) (π : Order I) : Finset (Fin I.n) :=
  (thirdReceipts I (reverseOrder π)).map Fin.revPerm.toEmbedding

private theorem mem_thirdReceipts (I : Instance) (π : Order I) (j : Fin I.n) :
    j ∈ thirdReceipts I π ↔ destAt I π j = 2 := by simp [thirdReceipts, j.isLt]

private theorem mem_reversedThirdReceipts (I : Instance) (π : Order I) (j : Fin I.n) :
    j ∈ reversedThirdReceipts I π ↔ destAt I (reverseOrder π) j.rev = 2 := by
  rw [reversedThirdReceipts, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change a.rev = j at he
    rw [← he, Fin.rev_rev]
    exact (mem_thirdReceipts I _ a).mp ha
  · intro h
    exact ⟨j.rev, (mem_thirdReceipts I _ j.rev).mpr h, Fin.rev_rev j⟩

private theorem reverse_third_eq_receipts (I : Instance) (π : Order I) :
    load (stateAfter I (reverseOrder π) I.n) 2 = ∑ j ∈ reversedThirdReceipts I π, I.size (π j) := by
  rw [load_eq_receipts I _ _ _ le_rfl, reversedThirdReceipts, Finset.sum_map]
  rfl

private theorem final_third_load_gt (I : Instance) (π : Order I) {j : Fin I.n} {k : ℕ}
    (hj : Opens I π j k) (hk : 2 < k) : 1 < load (stateAfter I π I.n) 2 + I.size (π j) :=
  (opens_refuses I π hj hk).trans_le (add_le_add_right (load_mono I π 2 j.isLt.le le_rfl) _)

/-- When the two third boxes have disjoint time supports, neither can consume
    the four marked endpoint items. An additional disjoint set can be counted. -/
private theorem separated_thirds_budget (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π))
    (hsep : R.third.rev.val < F.third.val) (Z : Finset (Fin I.n))
    (hZ : Disjoint Z ((thirdReceipts I π ∪ reversedThirdReceipts I π) ∪ endPositions F R)) :
    load (stateAfter I π I.n) 2 + load (stateAfter I (reverseOrder π) I.n) 2 +
      (I.size (π R.fifth.rev) + I.size (π R.fourth.rev) + I.size (π F.fourth) + I.size (π F.fifth)) +
      (∑ j ∈ Z, I.size (π j)) ≤ volume I := by
  classical
  let A := thirdReceipts I π
  let B := reversedThirdReceipts I π
  let E := endPositions F R
  have hA (j : Fin I.n) (hj : j ∈ A) : F.third.val ≤ j.val :=
    receipt_after_open I π F.hthird ((mem_thirdReceipts I π j).mp hj)
  have hB (j : Fin I.n) (hj : j ∈ B) : j.val ≤ R.third.rev.val := by
    have hh := receipt_after_open I _ R.hthird ((mem_reversedThirdReceipts I π j).mp hj)
    by_contra! he
    have he' := rev_lt_rev_of_lt he
    rw [Fin.rev_rev] at he'
    omega
  have hab : Disjoint A B := Finset.disjoint_left.mpr (fun j hj hk => by
    have := hA j hj
    have := hB j hk
    omega)
  obtain ⟨hLT, hTR, _⟩ := third_position_bounds I π hv F R
  obtain ⟨h01, _, h23⟩ := endpoint_pairs I π hv F R
  have hAE : Disjoint A E := Finset.disjoint_left.mpr (by
    intro j hj he
    have hh := hA j hj
    simp only [E, endPositions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact (by decide : 3 ≠ 2) ((opens_dest I π F.hfourth).symm.trans ((mem_thirdReceipts I π _).mp hj))
    · exact (by decide : 4 ≠ 2) ((opens_dest I π F.hfifth).symm.trans ((mem_thirdReceipts I π _).mp hj)))
  have hBE : Disjoint B E := Finset.disjoint_left.mpr (by
    intro j hj he
    have hh := hB j hj
    simp only [E, endPositions, Finset.mem_insert, Finset.mem_singleton] at he
    have hd := (mem_reversedThirdReceipts I π j).mp hj
    rcases he with rfl | rfl | rfl | rfl
    · rw [Fin.rev_rev] at hd
      exact (by decide : 4 ≠ 2) ((opens_dest I _ R.hfifth).symm.trans hd)
    · rw [Fin.rev_rev] at hd
      exact (by decide : 3 ≠ 2) ((opens_dest I _ R.hfourth).symm.trans hd)
    · omega
    · omega)
  have hsum := sum_union_le_volume I π (((A ∪ B) ∪ E) ∪ Z)
  have he : Disjoint (A ∪ B) E := Finset.disjoint_union_left.mpr ⟨hAE, hBE⟩
  rw [Finset.sum_union hZ.symm, Finset.sum_union he, Finset.sum_union hab] at hsum
  change (∑ j ∈ thirdReceipts I π, I.size (π j)) + (∑ j ∈ reversedThirdReceipts I π, I.size (π j)) +
    (∑ j ∈ E, I.size (π j)) + (∑ j ∈ Z, I.size (π j)) ≤ volume I at hsum
  rw [← reverse_third_eq_receipts I π] at hsum
  unfold thirdReceipts at hsum
  rw [← load_eq_receipts I π 2 I.n le_rfl] at hsum
  obtain ⟨hn01, hn02, hn03, hn12, hn13, hn23⟩ := ends_ne hv F R
  have hE : (∑ j ∈ E, I.size (π j)) =
      I.size (π R.fifth.rev) + (I.size (π R.fourth.rev) + (I.size (π F.fourth) + I.size (π F.fifth))) := by
    simp [E, endPositions, Finset.sum_insert, hn01, hn02, hn03, hn12, hn13, hn23]
  rw [hE] at hsum
  linarith only [hsum]

private theorem separated_compatible_impossible (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) (hsep : R.third.rev.val < F.third.val)
    (hfit : I.size (π F.fourth) + I.size (π F.fifth) ≤ 1) : False := by
  have hn : ∃ j : Fin I.n, F.fourth.val < j.val ∧ j.val < F.fifth.val ∧ destAt I π j = 3 ∧
      (1 : ℝ) / 3 < I.size (π j) := by
    by_contra! h
    exact (not_lt_of_ge hfit) (fourth_fifth_incompatible_of_small_receipts I π hv F.hfourth F.hfifth h)
  obtain ⟨j, hj4, hj5, hdest, hjbig⟩ := hn
  obtain ⟨h01, h12, _⟩ := endpoint_pairs I π hv F R
  have h34 := third_before_fourth I π F
  have hdisj : Disjoint ({j} : Finset (Fin I.n))
      ((thirdReceipts I π ∪ reversedThirdReceipts I π) ∪ endPositions F R) := by
    apply Finset.disjoint_left.mpr
    intro k hk hm
    have hk' := Finset.mem_singleton.mp hk
    subst k
    simp only [endPositions, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with (hf | hr) | (h0 | h1 | h2 | h3)
    · have hd := (mem_thirdReceipts I π j).mp hf
      omega
    · have hd := receipt_after_open I _ R.hthird ((mem_reversedThirdReceipts I π j).mp hr)
      have he := rev_lt_rev_of_lt (show R.third.rev.val < j.val by omega)
      rw [Fin.rev_rev] at he
      omega
    · have he := congrArg Fin.val h0; omega
    · have he := congrArg Fin.val h1; omega
    · have he := congrArg Fin.val h2; omega
    · have he := congrArg Fin.val h3; omega
  have hs := separated_thirds_budget I π hv F R hsep {j} hdisj
  rw [Finset.sum_singleton] at hs
  have hf := final_third_load_gt I π F.hfourth (by decide)
  have hr := final_third_load_gt I _ R.hfourth (by decide)
  have hb := (fourth_fifth_non_small I π hv F.hfourth F.hfifth).2
  have hb' := (fourth_fifth_non_small I _ hv R.hfourth R.hfifth).2
  simp only [reverseOrder_apply] at hr hb'
  linarith only [hs, hv, hf, hr, hb, hb', hjbig]

-- A strict separation of the third boxes forces one of the end pairs to be
-- compatible, then the additional receipt contradicts the exact volume budget.
private theorem thirds_agree (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) : F.third = R.third.rev := by
  have hle := (third_position_bounds I π hv F R).2.2
  by_contra hn
  have hsep : R.third.rev.val < F.third.val := by
    have he : F.third.val ≠ R.third.rev.val := fun h => hn (Fin.ext h)
    omega
  by_cases hfit : I.size (π F.fourth) + I.size (π F.fifth) ≤ 1
  · exact separated_compatible_impossible I π hv F R hsep hfit
  by_cases hfit' : I.size (π R.fourth.rev) + I.size (π R.fifth.rev) ≤ 1
  · have he := (reverseOrder_reverse π).symm
    let F' : FiveOpeners I (reverseOrder (reverseOrder π)) :=
      ⟨F.third, F.fourth, F.fifth, he ▸ F.hthird, he ▸ F.hfourth, he ▸ F.hfifth⟩
    have hthird : F'.third = F.third := rfl
    have hsep' : F'.third.rev.val < R.third.val := by
      have hr := rev_lt_rev_of_lt hsep
      simpa only [hthird, Fin.rev_rev] using hr
    exact separated_compatible_impossible I (reverseOrder π) hv R F' hsep' hfit'
  have hb := separated_thirds_budget I π hv F R hsep ∅ (Finset.disjoint_empty_left _)
  rw [Finset.sum_empty, add_zero] at hb
  have h1 := final_third_load_gt I π F.hfourth (by decide)
  have h2 := final_third_load_gt I π F.hfifth (by decide)
  have h3 := final_third_load_gt I _ R.hfourth (by decide)
  have h4 := final_third_load_gt I _ R.hfifth (by decide)
  simp only [reverseOrder_apply] at h3 h4
  linarith only [hfit, hfit', hb, hv, h1, h2, h3, h4]

private def fivePositions {I : Instance} {π : Order I} (F : FiveOpeners I π)
    (R : FiveOpeners I (reverseOrder π)) : Finset (Fin I.n) := insert F.third (endPositions F R)

private theorem fivePositions_card (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) : (fivePositions F R).card = 5 := by
  have h01 := (endpoint_pairs I π hv F R).1
  have h34 := (endpoint_pairs I π hv F R).2.2
  have h12 := (third_position_bounds I π hv F R).1
  have h23 := third_before_fourth I π F
  have hn : F.third ∉ endPositions F R := by
    simp only [endPositions, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Fin.ne_of_lt (h01.trans h12)).symm, (Fin.ne_of_lt h12).symm,
      Fin.ne_of_lt h23, Fin.ne_of_lt (h23.trans h34)⟩
  rw [fivePositions, Finset.card_insert_of_notMem hn, endPositions_card hv F R]

private theorem fivePositions_nonSmall (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) (j : Fin I.n)
    (hj : j ∈ fivePositions F R) : 1 / 3 < I.size (π j) := by
  obtain ⟨hf4, hf5⟩ := fourth_fifth_non_small I π hv F.hfourth F.hfifth
  obtain ⟨hr4, hr5⟩ := fourth_fifth_non_small I _ hv R.hfourth R.hfifth
  simp only [fivePositions, endPositions, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · have he : F.third.rev = R.third := by rw [thirds_agree I π hv F R, Fin.rev_rev]
    exact common_third_nonSmall I π hv F.hthird (he ▸ R.hthird)
  · exact hr5
  · exact hr4
  · exact hf4
  · exact hf5

/-- The ordered endpoint and common-opener argument excludes double five for
    at most four non-small labels (in fact the argument needs a fifth label). -/
theorem five_nonSmall_of_double_five (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (hf : 5 ≤ bins I π) (hr : 5 ≤ bins I (reverseOrder π)) : 5 ≤ (nonSmall I).card := by
  obtain ⟨F⟩ := five_openers I π hf
  obtain ⟨R⟩ := five_openers I _ hr
  have hsub : (fivePositions F R).map π.toEmbedding ⊆ nonSmall I := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (mem_nonSmall I _).mpr (fivePositions_nonSmall I π hv F R i hi)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_map, fivePositions_card I π hv F R] at hc

/-- EXT-3 for a stock of at most four non-small labels. -/
theorem expectedBins_le_of_at_most_four (I : Instance) (hv : volume I ≤ 3)
    (hc : (nonSmall I).card ≤ 4) : expectedBins I ≤ (9 / 2 : ℝ) := by
  apply expectedBins_le_nine_halves_of_no_double_five I hv
  rintro π ⟨hf, hr⟩
  have hh := five_nonSmall_of_double_five I π hv hf hr
  omega

private def backFive (I : Instance) (π : Order I) (F : FiveOpeners I π) :
    FiveOpeners I (reverseOrder (reverseOrder π)) :=
  let h := (reverseOrder_reverse π).symm
  ⟨F.third, F.fourth, F.fifth, h ▸ F.hthird, h ▸ F.hfourth, h ▸ F.hfifth⟩

private theorem ends_incompatible_of_at_most_five (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    (hc : (nonSmall I).card ≤ 5) (F : FiveOpeners I π) (R : FiveOpeners I (reverseOrder π)) :
    1 < I.size (π F.fourth) + I.size (π F.fifth) := by
  have hsub : (fivePositions F R).map π.toEmbedding ⊆ nonSmall I := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (mem_nonSmall I _).mpr (fivePositions_nonSmall I π hv F R i hi)
  have heq : (fivePositions F R).map π.toEmbedding = nonSmall I := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_map, fivePositions_card I π hv F R]
    exact hc
  apply fourth_fifth_incompatible_of_small_between I π hv F.hfourth F.hfifth
  intro j hj4 hj5
  by_contra! hj
  have hm := (mem_nonSmall I (π j)).mpr hj
  rw [← heq] at hm
  obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp hm
  have hij : i = j := π.injective hei
  subst i
  have h34 := third_before_fourth I π F
  obtain ⟨h01, h12, _⟩ := endpoint_pairs I π hv F R
  simp only [fivePositions, endPositions, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h0 | h1 | h2 | h3 | h4 <;> first
    | have hh := congrArg Fin.val h0; omega
    | have hh := congrArg Fin.val h1; omega
    | have hh := congrArg Fin.val h2; omega
    | have hh := congrArg Fin.val h3; omega
    | have hh := congrArg Fin.val h4; omega

private theorem fin3_exhaust {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  by_contra! h
  have hv {i j : Fin 3} (h : i ≠ j) : i.val ≠ j.val := fun he => h (Fin.ext he)
  obtain ⟨hda, hdb, hdc⟩ := h
  have := hv hab
  have := hv hac
  have := hv hbc
  have := hv hda
  have := hv hdb
  have := hv hdc
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  omega

private theorem no_three_in_row (I : Instance) {f : Label I → Fin 3}
    (hf : ∀ j, rowLoad I f j ≤ 1) {a b c : Label I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 1 / 3 < I.size a) (hb : 1 / 3 < I.size b) (hc : 1 / 3 < I.size c)
    (heab : f a = f b) (heac : f a = f c) : False := by
  classical
  have hsub : ({a, b, c} : Finset (Label I)) ⊆ Finset.univ.filter (fun j => f j = f a) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [heab.symm, heac.symm]
  have hs := (Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun i _ _ => (I.size_pos i).le)).trans (hf (f a))
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hs
  linarith only [hs, ha, hb, hc]

private theorem middle_has_partner (I : Instance) {f : Label I → Fin 3} (hf : ∀ j, rowLoad I f j ≤ 1)
    {a b c d e : Label I} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hab : a ≠ b) (hcd : c ≠ d) (hL : 1 < I.size a + I.size b) (hR : 1 < I.size c + I.size d) :
    f e = f a ∨ f e = f b ∨ f e = f c ∨ f e = f d := by
  by_contra! h
  obtain ⟨hea, heb, hec, hed⟩ := h
  have hfab : f a ≠ f b := fun he => (not_lt_of_ge (fit_if_same_row I hf hab he)) hL
  have hfcd : f c ≠ f d := fun he => (not_lt_of_ge (fit_if_same_row I hf hcd he)) hR
  rcases fin3_exhaust hea heb hfab (d := f c) with hc | hc | hc
  · exact hec hc.symm
  · rcases fin3_exhaust hea heb hfab (d := f d) with hd | hd | hd
    · exact hed hd.symm
    · exact hfcd (hc.trans hd.symm)
    · have h1 := fit_if_same_row I hf hac hc.symm
      have h2 := fit_if_same_row I hf hbd hd.symm
      linarith only [h1, h2, hL, hR]
  · rcases fin3_exhaust hea heb hfab (d := f d) with hd | hd | hd
    · exact hed hd.symm
    · have h1 := fit_if_same_row I hf had hd.symm
      have h2 := fit_if_same_row I hf hbc hc.symm
      linarith only [h1, h2, hL, hR]
    · exact hfcd (hc.trans hd.symm)

private theorem left_partner_impossible (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {f : Label I → Fin 3} (hf : ∀ j, rowLoad I f j ≤ 1) (F : FiveOpeners I π)
    {p q : Fin I.n} (hp : p.val < F.third.val) (hq : q.val < F.third.val) (hpq : p ≠ q)
    (hbigp : 1 / 3 < I.size (π p)) (hbige : 1 / 3 < I.size (π F.third))
    (hL : 1 < I.size (π p) + I.size (π q)) (hR : 1 < I.size (π F.fourth) + I.size (π F.fifth))
    (hpartner : f (π F.third) = f (π p)) : False := by
  have h34 := third_before_fourth I π F
  have h45 := fourth_before_fifth I π F
  obtain ⟨hb4, hb5⟩ := fourth_fifth_non_small I π hv F.hfourth F.hfifth
  have hne {i j : Fin I.n} (h : i.val < j.val) : π i ≠ π j :=
    fun he => Fin.ne_of_lt h (π.injective he)
  have hep := fit_if_same_row I hf (hne hp).symm hpartner
  have heq : I.size (π F.third) < I.size (π q) := by linarith only [hep, hL]
  have hfeq : f (π F.third) ≠ f (π q) := fun h => (not_lt_of_ge
    (fit_if_same_row I hf (fun h' => hpq (π.injective h')) (hpartner.symm.trans h))) hL
  have hf4 : f (π F.third) ≠ f (π F.fourth) := fun h =>
    no_three_in_row I hf (hne hp).symm (hne h34) (hne (hp.trans h34)) hbige hbigp hb4 hpartner h
  have hf5 : f (π F.third) ≠ f (π F.fifth) := fun h =>
    no_three_in_row I hf (hne hp).symm (hne (h34.trans h45)) (hne (hp.trans (h34.trans h45)))
      hbige hbigp hb5 hpartner h
  have hf45 : f (π F.fourth) ≠ f (π F.fifth) := fun h =>
    (not_lt_of_ge (fit_if_same_row I hf (hne h45) h)) hR
  have hfit : I.size (π q) + I.size (π F.fourth) ≤ 1 ∨ I.size (π q) + I.size (π F.fifth) ≤ 1 := by
    rcases fin3_exhaust hf4 hf5 hf45 (d := f (π q)) with h | h | h
    · exact (hfeq h.symm).elim
    · exact Or.inl (fit_if_same_row I hf (hne (hq.trans h34)) h)
    · exact Or.inr (fit_if_same_row I hf (hne (hq.trans (h34.trans h45))) h)
  let a := destAt I π q
  have ha : a < 2 := by
    have hd := destAt_lt I π q
    have hm := length_mono I π (show q.val + 1 ≤ F.third.val by omega) F.third.isLt.le
    rw [F.hthird.1] at hm
    exact hd.trans_le hm
  have hq0 : 0 ≤ load (stateAfter I π q.val) a := by
    have hm := load_mono I π a (Nat.zero_le q.val) q.isLt.le
    simpa [stateAfter, load, runFrom] using hm
  have hqa : I.size (π q) ≤ load (stateAfter I π (q.val + 1)) a := by
    rw [stateAfter_succ, load_step]
    change _ ≤ load (stateAfter I π q.val) a + (if a = destAt I π q then I.size (π q) else 0)
    rw [if_pos (show a = destAt I π q from rfl)]
    linarith only [hq0]
  have hma := load_mono I π a (show q.val + 1 ≤ F.third.val + 1 by omega) (Nat.succ_le_of_lt F.third.isLt)
  have hheavy := heq.trans_le (hqa.trans hma)
  have hsingleton (j : Fin I.n) (h1 : F.third.val < j.val) (h2 : j.val ≤ F.fifth.val) :
      load (stateAfter I π j.val) 2 = I.size (π F.third) :=
    third_stays_singleton I π hv F.hthird F.hfourth F.hfifth hR ha hheavy h1 h2
  rcases hfit with h | h
  · have h3 := hsingleton F.fourth h34 h45.le
    have h4 := opens_refuses I π F.hfourth (b := 2) (by decide)
    linarith only [heq, h, h3, h4]
  · have h3 := hsingleton F.fifth (h34.trans h45) le_rfl
    have h4 := opens_refuses I π F.hfifth (b := 2) (by decide)
    linarith only [heq, h, h3, h4]

private theorem double_five_impossible (I : Instance) (π : Order I) (hpack : Feasible I 3)
    (hc : (nonSmall I).card ≤ 5) (hf : 5 ≤ bins I π) (hr : 5 ≤ bins I (reverseOrder π)) : False := by
  have hv : volume I ≤ 3 := volume_le_of_feasible I hpack
  obtain ⟨F⟩ := five_openers I π hf
  obtain ⟨R⟩ := five_openers I _ hr
  let F' := backFive I π F
  have hF := ends_incompatible_of_at_most_five I π hv hc F R
  have hR := ends_incompatible_of_at_most_five I (reverseOrder π) hv hc R F'
  have hR' : 1 < I.size (π R.fourth.rev) + I.size (π R.fifth.rev) := hR
  have hmid := thirds_agree I π hv F R
  have hmid' : F.third.rev = R.third := by rw [hmid, Fin.rev_rev]
  have hmidbig := common_third_nonSmall I π hv F.hthird (hmid' ▸ R.hthird)
  have hmidbig' : (1 : ℝ) / 3 < I.size (reverseOrder π R.third) := by
    rw [reverseOrder_apply, ← hmid]
    exact hmidbig
  obtain ⟨hR4, hR5⟩ := fourth_fifth_non_small I _ hv R.hfourth R.hfifth
  obtain ⟨hF4, hF5⟩ := fourth_fifth_non_small I π hv F.hfourth F.hfifth
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := ends_ne hv F R
  obtain ⟨f, hf⟩ := hpack
  have hne {i j : Fin I.n} (h : i ≠ j) : π i ≠ π j := fun he => h (π.injective he)
  have hleft4 : R.fourth.rev.val < F.third.val := (third_position_bounds I π hv F R).1
  have hleft5 : R.fifth.rev.val < F.third.val := ((endpoint_pairs I π hv F R).1).trans hleft4
  have hright4 : F.fourth.rev.val < R.third.val := by
    rw [← hmid']
    exact rev_lt_rev_of_lt (third_before_fourth I π F)
  have hright5 : F.fifth.rev.val < R.third.val :=
    (rev_lt_rev_of_lt (fourth_before_fifth I π F)).trans hright4
  have hrevne : F.fourth.rev ≠ F.fifth.rev := fun h => n23 (Fin.revPerm.injective h)
  have hF' : 1 < I.size (reverseOrder π F.fourth.rev) + I.size (reverseOrder π F.fifth.rev) := by
    simpa only [reverseOrder_apply, Fin.rev_rev] using hF
  have hF4' : (1 : ℝ) / 3 < I.size (reverseOrder π F.fourth.rev) := by simpa using hF4
  have hF5' : (1 : ℝ) / 3 < I.size (reverseOrder π F.fifth.rev) := by simpa using hF5
  rcases middle_has_partner I hf (e := π F.third) (hne n02) (hne n03) (hne n12) (hne n13)
    (hne n01) (hne n23) (by linarith only [hR']) hF with h | h | h | h
  · exact left_partner_impossible I π hv hf F hleft5 hleft4 n01 hR5 hmidbig (by linarith only [hR']) hF h
  · exact left_partner_impossible I π hv hf F hleft4 hleft5 n01.symm hR4 hmidbig hR' hF h
  · apply left_partner_impossible I (reverseOrder π) hv hf R hright4 hright5 hrevne hF4' hmidbig' hF' hR
    simpa only [reverseOrder_apply, Fin.rev_rev, ← hmid] using h
  · apply left_partner_impossible I (reverseOrder π) hv hf R hright5 hright4 hrevne.symm hF5' hmidbig'
      (by linarith only [hF']) hR
    simpa only [reverseOrder_apply, Fin.rev_rev, ← hmid] using h

/-- No order and its positional reversal both use five bins in the at-most-five
    branch. The branch includes the four-label and three-label subcases. -/
theorem no_double_five_of_at_most_five (I : Instance) (π : Order I) (hpack : Feasible I 3)
    (hc : (nonSmall I).card ≤ 5) : ¬(5 ≤ bins I π ∧ 5 ≤ bins I (reverseOrder π)) :=
  fun ⟨hf, hr⟩ => double_five_impossible I π hpack hc hf hr

/-- The reversal subcase actually proves the bound nine halves. -/
theorem expectedBins_le_of_at_most_five (I : Instance) (hpack : Feasible I 3)
    (hc : (nonSmall I).card ≤ 5) : expectedBins I ≤ (9 / 2 : ℝ) :=
  expectedBins_le_nine_halves_of_no_double_five I (volume_le_of_feasible I hpack)
    (fun π => no_double_five_of_at_most_five I π hpack hc)

/-- EXT-3, with the exact frozen signature and no external premise. -/
theorem threeBins : ∀ I : Instance, opt I = 3 → expectedBins I ≤ (24 / 5 : ℝ) := by
  apply threeBins_of_at_most_five
  intro I hopt hsmall
  have hpack := (opt_spec I).2.1
  rw [hopt] at hpack
  exact (expectedBins_le_of_at_most_five I hpack hsmall).trans (by linarith)

end
end BFAbsolute.ThreeBins
