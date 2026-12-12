import BFAbsolute.Rank78.FeeTotals

/-! Offline row and total fee budgets for the mode at or below a third. -/

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section

/-- Marked labels above the strict pair threshold in mode 0. -/
def feeSmallMarked (I : Instance) (x : ℝ) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter fun a => (1 / 4 < I.size a ∧ I.size a ≤ 1 / 2) ∧ (1 - x) / 2 < I.size a

private theorem small_pair_volume {I : Instance} {S : Finset (Label I)} {a b : Label I}
    (hcap : (∑ i ∈ S, I.size i) ≤ 1) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    I.size a + I.size b ≤ 1 := by
  classical
  have hsub : ({a, b} : Finset (Label I)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hvol := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun i _ _ => (I.size_pos i).le)
  rw [Finset.sum_pair hne] at hvol
  exact hvol.trans hcap

/-- A small-mode row has one free eligible label; a second requires a weak
mark or missing price. Mixed large and marked eligibility is infeasible. -/
theorem fee_row_counts_small {I : Instance} {x : ℝ} (hx : x ≤ 1 / 3)
    (S : Finset (Label I)) (hcap : (∑ a ∈ S, I.size a) ≤ 1) :
    (feeLarge I x S).card + (feeSmallMarked I x S).card ≤
      1 + (feeWeak I x S).card + feeRowDeficit I S := by
  classical
  let B := feeLarge I x S
  let E := feeSmallMarked I x S
  let W := feeWeak I x S
  let d := feeRowDeficit I S
  change B.card + E.card ≤ 1 + W.card + d
  have hB (a : Label I) (ha : a ∈ B) : a ∈ S ∧ (1 / 2 < I.size a ∧ 1 - x < I.size a) :=
    Finset.mem_filter.mp ha
  have hE (a : Label I) (ha : a ∈ E) : a ∈ S ∧ (IsMarked (I.size a) ∧ (1 - x) / 2 < I.size a) :=
    Finset.mem_filter.mp ha
  by_cases hBpos : 0 < B.card
  · have hBone : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hne
      obtain ⟨haS, haHalf, _⟩ := hB a ha
      obtain ⟨hbS, hbHalf, _⟩ := hB b hb
      have hvol := small_pair_volume hcap haS hbS hne
      linarith only [hvol, haHalf, hbHalf]
    have hEzero : E.card = 0 := by
      by_contra hpos
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hBpos
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
      obtain ⟨haS, haHalf, hax⟩ := hB a ha
      obtain ⟨hbS, hbMark, hbx⟩ := hE b hb
      have hne : a ≠ b := by
        intro he
        rw [he] at haHalf
        exact (not_lt_of_ge hbMark.2) haHalf
      have hvol := small_pair_volume hcap haS hbS hne
      linarith only [hx, hax, hbx, hvol]
    omega
  have hBzero : B.card = 0 := by omega
  have hEtwo : E.card ≤ 2 := by
    by_contra! h
    have hthree : (3 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast (show 3 ≤ E.card by omega)
    have hthird (a : Label I) (ha : a ∈ E) : 1 / 3 < I.size a := by
      linarith only [hx, (hE a ha).2.2]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have hsum : (∑ _b ∈ E, (1 / 3 : ℝ)) < (∑ b ∈ E, I.size b) :=
      Finset.sum_lt_sum (s := E) (fun b hb => (hthird b hb).le) ⟨a, ha, hthird a ha⟩
    have hsub : E ⊆ S := fun b hb => (hE b hb).1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
      (fun i _ _ => (I.size_pos i).le)
    have hvol : (E.card : ℝ) * (1 / 3) < 1 := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using hsum.trans_le (hle.trans hcap)
    linarith only [hvol, hthree]
  by_cases hpay : 0 < W.card + d
  · omega
  have hfull : (∑ a ∈ S, units I a) = 3 := by
    have hd : d = 0 := by omega
    change 3 - (∑ a ∈ S, units I a) = 0 at hd
    have hbill : (∑ a ∈ S, units I a) ≤ 3 :=
      row_units_le_three S I.size (1 / 4) le_rfl (fun a _ => I.size_pos a) hcap
    omega
  let L := S.filter fun a => 1 / 2 < I.size a
  let M := S.filter fun a => 1 / 4 < I.size a ∧ I.size a ≤ 1 / 2
  have hEM : E ⊆ M := fun a ha => Finset.mem_filter.mpr ⟨(hE a ha).1, (hE a ha).2.1⟩
  have htypes : (L.card = 1 ∧ M.card = 1) ∨ (L.card = 0 ∧ M.card = 3) :=
    full_row_types S I.size (1 / 4) (by norm_num) hfull
  rcases htypes with ⟨_, hm⟩ | ⟨_, hm⟩
  · have hle := Finset.card_le_card hEM
    omega
  · have hEone : E.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hab
      have hnot : ¬ M ⊆ ({a, b} : Finset (Label I)) := by
        intro hsub
        have hle := Finset.card_le_card hsub
        have hpair : ({a, b} : Finset (Label I)).card = 2 := by simp [hab]
        omega
      obtain ⟨c, hc, hcnot⟩ := Finset.not_subset.mp hnot
      obtain ⟨hcS, hcM⟩ : c ∈ S ∧ IsMarked (I.size c) := Finset.mem_filter.mp hc
      have hcx : x ≤ I.size c := by
        apply le_of_not_gt
        intro hlt
        have hcW : c ∈ W := Finset.mem_filter.mpr ⟨hcS, hcM, hlt⟩
        have hwpos := Finset.card_pos.mpr ⟨c, hcW⟩
        omega
      have hsub : ({c, a, b} : Finset (Label I)) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hcS, Finset.insert_subset_iff.mpr
          ⟨(hE a ha).1, Finset.singleton_subset_iff.mpr (hE b hb).1⟩⟩
      have hvol := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
        (fun i _ _ => (I.size_pos i).le)
      rw [Finset.sum_insert hcnot, Finset.sum_pair hab] at hvol
      linarith only [hvol, hcap, hcx, (hE a ha).2.2, (hE b hb).2.2]
    omega

private theorem small_sum_row_filter {I : Instance} {k : ℕ} (f : Label I → Fin k)
    (p : Label I → Prop) [DecidablePred p] :
    (∑ j : Fin k, ((Finset.univ.filter fun a => f a = j).filter p).card) =
      (Finset.univ.filter p).card := by
  have hswap (j : Fin k) : ((Finset.univ.filter fun a => f a = j).filter p) =
      (Finset.univ.filter p).filter (fun a => f a = j) := by
    ext a
    simp [and_comm]
  simp only [hswap]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem small_sum_row_deficit (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) :
    (∑ j : Fin (opt I), feeRowDeficit I (Finset.univ.filter fun a => f a = j)) = D I := by
  let S (j : Fin (opt I)) := Finset.univ.filter fun a => f a = j
  change (∑ j, feeRowDeficit I (S j)) = D I
  have hrow (j : Fin (opt I)) : feeRowDeficit I (S j) + (∑ a ∈ S j, units I a) = 3 :=
    Nat.sub_add_cancel (row_units_le_three (S j) I.size (1 / 4) le_rfl
      (fun a _ => I.size_pos a) (hf j))
  have hsum : (∑ j, (feeRowDeficit I (S j) + (∑ a ∈ S j, units I a))) = ∑ _j : Fin (opt I), 3 :=
    Finset.sum_congr rfl (fun j _ => hrow j)
  have hpart : (∑ j, ∑ a ∈ S j, units I a) = ∑ a : Label I, units I a :=
    Finset.sum_fiberwise Finset.univ f (units I)
  rw [Finset.sum_add_distrib, hpart] at hsum
  have htotal : (∑ j, feeRowDeficit I (S j)) + (∑ a : Label I, units I a) = 3 * opt I := by
    simpa [Nat.mul_comm] using hsum
  have hD := sum_units_add_D I
  omega

/-- Total eligible labels in an optimal packing, before using the rank. -/
theorem optimal_fee_counts_small (I : Instance) {x : ℝ} (hx : x ≤ 1 / 3) :
    (feeLarge I x Finset.univ).card + (feeSmallMarked I x Finset.univ).card ≤
      opt I + (feeWeak I x Finset.univ).card + D I := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (opt I))))
    (fun j _ => fee_row_counts_small hx (Finset.univ.filter fun a => f a = j) (hf j))
  have hD := small_sum_row_deficit I f hf
  simp only [Finset.sum_add_distrib, feeLarge, feeSmallMarked, feeWeak, small_sum_row_filter, hD] at hsum
  simpa [feeLarge, feeSmallMarked, feeWeak] using hsum

private theorem fee_le_small_categories {x s : ℝ} (hx : IsMarked x) (hthird : x ≤ 1 / 3) :
    fee x s ≤ (if 1 / 2 < s ∧ 1 - x < s then cutWidth x else 0) +
      (if (1 / 4 < s ∧ s ≤ 1 / 2) ∧ (1 - x) / 2 < s then cutWidth x else 0) := by
  have hmode : feeMode x = .small := by rw [feeMode, if_pos hthird]
  by_cases hbig : 1 / 2 < s
  · have hm : ¬ (1 / 4 < s ∧ s ≤ 1 / 2) := fun h => (not_le_of_gt hbig) h.2
    by_cases hclear : 1 - x < s
    · rw [fee, if_pos hbig, if_pos hclear, if_pos ⟨hbig, hclear⟩]
      simpa only [hm, false_and, if_false, add_zero] using shortfall_le_width hx hclear.le
    · rw [fee, if_pos hbig, if_neg hclear, if_neg (fun h => hclear h.2)]
      simp only [hm, false_and, if_false, add_zero, le_refl]
  have hhalf := le_of_not_gt hbig
  by_cases hmarked : 1 / 4 < s
  · rw [fee, if_neg hbig, if_pos hmarked, if_pos hmode, smallBonus]
    simp only [hbig, false_and, if_false, zero_add, hmarked, hhalf, true_and]
    by_cases heligible : (1 - x) / 2 < s
    · simpa only [if_pos heligible] using (min_le_left (cutWidth x) (4 - 8 * s))
    · simp only [if_neg heligible, le_refl]
  · rw [fee, if_neg hbig, if_neg hmarked, if_neg (fun h => hbig h.1)]
    have hm : ¬ (1 / 4 < s ∧ s ≤ 1 / 2) := fun h => hmarked h.1
    simp only [hm, false_and, if_false, add_zero, le_refl]

/-- Actual mode-0 fees, using the number of strictly smaller marks as the
zero-based rank interface. Equal-sized marks do not count against `j`. -/
theorem total_fee_small (I : Instance) {x : ℝ} (hx : IsMarked x) (hthird : x ≤ 1 / 3)
    {j : ℕ} (hweak : (feeWeak I x Finset.univ).card ≤ j) :
    (∑ a : Label I, fee x (I.size a)) ≤ 2 * ((opt I : ℝ) + j + D I) / 3 := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Label I)))
    (fun a _ => fee_le_small_categories (s := I.size a) hx hthird)
  have hfees : (∑ a : Label I, fee x (I.size a)) ≤
      ((feeLarge I x Finset.univ).card : ℝ) * cutWidth x +
      ((feeSmallMarked I x Finset.univ).card : ℝ) * cutWidth x := by
    simpa only [Finset.sum_add_distrib, ← Finset.sum_filter, feeLarge, feeSmallMarked,
      Finset.sum_const, nsmul_eq_mul] using hsum
  have hcount := optimal_fee_counts_small I hthird
  have hcountNat : (feeLarge I x Finset.univ).card + (feeSmallMarked I x Finset.univ).card ≤
      opt I + j + D I := by omega
  let n : ℝ := ((feeLarge I x Finset.univ).card : ℝ) + ((feeSmallMarked I x Finset.univ).card : ℝ)
  have hn : n ≤ (opt I : ℝ) + j + D I := by dsimp [n]; exact_mod_cast hcountNat
  have hn0 : 0 ≤ n := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc : cutWidth x ≤ (2 : ℝ) / 3 := by unfold cutWidth; linarith only [hthird]
  rw [← add_mul] at hfees
  calc
    _ ≤ n * cutWidth x := hfees
    _ ≤ n * (2 / 3) := mul_le_mul_of_nonneg_left hc hn0
    _ ≤ ((opt I : ℝ) + j + D I) * (2 / 3) := mul_le_mul_of_nonneg_right hn (by norm_num)
    _ = _ := by linarith only

end

end BFAbsolute.Rank78
