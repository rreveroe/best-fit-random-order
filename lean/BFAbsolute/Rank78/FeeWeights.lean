import BFAbsolute.Rank78.FeeLocal
import Mathlib.Order.Interval.Set.Defs

/-! Raw fee-adjusted real-label weights and the budget on each feasible offline row. -/

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section

/-- The size-based weight before the fee, in six-box units. -/
def baseFeeWeight (s : ℝ) : ℝ := 8 * s - 3 * (priceUnits (1 / 4) s : ℝ)

/-- Adjusted weight on the actual size, before filling volume or deducting deficits. -/
def rawFeeWeight (x s : ℝ) : ℝ := baseFeeWeight s + fee x s

/-- Only this class may gain weight past zero from its fee. -/
def SmallFeeQualifies (x s : ℝ) : Prop :=
  feeMode x = .small ∧ IsMarked s ∧ (1 - x) / 2 < s

theorem feeMode_eq_small_iff {x : ℝ} : feeMode x = .small ↔ x ≤ 1 / 3 := by
  unfold feeMode
  by_cases h : x ≤ 1 / 3
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    split <;> exact Iff.intro (by intro he; cases he) (fun he => (h he).elim)

theorem feeMode_eq_middle_iff {x : ℝ} : feeMode x = .middle ↔ 1 / 3 < x ∧ x ≤ 3 / 8 := by
  unfold feeMode
  by_cases h : x ≤ 1 / 3
  · rw [if_pos h]
    exact Iff.intro (by intro he; cases he) (fun he => (not_lt_of_ge h he.1).elim)
  · rw [if_neg h]
    by_cases h' : x ≤ 3 / 8
    · rw [if_pos h']; exact ⟨fun _ => ⟨lt_of_not_ge h,h'⟩, fun _ => rfl⟩
    · rw [if_neg h']; exact Iff.intro (by intro he; cases he) (fun he => (h' he.2).elim)

theorem feeMode_eq_large_iff {x : ℝ} : feeMode x = .large ↔ 3 / 8 < x := by
  unfold feeMode
  by_cases h : x ≤ 3 / 8
  · rw [if_pos h]
    split <;> exact Iff.intro (by intro he; cases he) (fun he => (not_lt_of_ge h he).elim)
  · have h' : ¬ x ≤ 1 / 3 := by
      intro hx
      linarith only [hx, lt_of_not_ge h]
    rw [if_neg h', if_neg h]
    exact ⟨fun _ => lt_of_not_ge h, fun _ => rfl⟩

private theorem baseFeeWeight_of_le_quarter {s : ℝ} (hs : s ≤ 1 / 4) :
    baseFeeWeight s = 8 * s := by
  rw [baseFeeWeight, priceUnits, if_pos hs]
  norm_num

private theorem baseFeeWeight_of_marked {s : ℝ} (hs : IsMarked s) :
    baseFeeWeight s = 8 * s - 3 := by
  rw [baseFeeWeight, priceUnits, if_neg (not_le_of_gt hs.1), if_pos hs.2]
  norm_num

private theorem baseFeeWeight_of_large {s : ℝ} (hs : 1 / 2 < s) :
    baseFeeWeight s = 8 * s - 6 := by
  have hq : ¬ s ≤ 1 / 4 := by
    intro h
    linarith only [hs, h]
  norm_num [baseFeeWeight, priceUnits, hq, not_le_of_gt hs]

/-- An eligible large item's fee raises a negative weight to zero and leaves
an already nonnegative weight unchanged. -/
theorem rawFeeWeight_eligible_large {x s : ℝ} (hs : 1 / 2 < s) (he : 1 - x < s) :
    rawFeeWeight x s = max 0 (8 * s - 6) := by
  rw [rawFeeWeight, baseFeeWeight_of_large hs, fee, if_pos hs, if_pos he, shortfall]
  by_cases h : 6 ≤ 8 * s
  · rw [max_eq_left (sub_nonpos.mpr h), add_zero, max_eq_right (sub_nonneg.mpr h)]
  · have h' : 8 * s ≤ 6 := le_of_not_ge h
    rw [max_eq_right (sub_nonneg.mpr h'), max_eq_left (sub_nonpos.mpr h')]
    linarith

theorem fee_eq_min_of_small_qualifies {x s : ℝ} (h : SmallFeeQualifies x s) :
    fee x s = min (cutWidth x) (4 - 8 * s) := by
  rw [fee, if_neg (not_lt_of_ge h.2.1.2), if_pos h.2.1.1, if_pos h.1, smallBonus, if_pos h.2.2]

theorem rawFeeWeight_small_qualifies {x s : ℝ} (hx : IsMarked x) (h : SmallFeeQualifies x s) :
    0 < rawFeeWeight x s ∧ rawFeeWeight x s ≤ 1 := by
  rw [rawFeeWeight, baseFeeWeight_of_marked h.2.1, fee_eq_min_of_small_qualifies h]
  constructor
  · have hcut : -(8 * s - 3) < cutWidth x := by
      unfold cutWidth
      linarith only [hx.1, h.2.2]
    have hvol : -(8 * s - 3) < 4 - 8 * s := by linarith
    have h := lt_min hcut hvol
    linarith only [h]
  · have h := min_le_right (cutWidth x) (4 - 8 * s)
    linarith only [h]

/-- In all other classes the fee can only cancel the unadjusted negative part.
In particular an eligible large item of size above three quarters pays zero. -/
theorem fee_le_negPart_of_not_small_qualifies {x s : ℝ} (h : ¬ SmallFeeQualifies x s) :
    fee x s ≤ max 0 (-baseFeeWeight s) := by
  by_cases hb : 1 / 2 < s
  · rw [fee, if_pos hb]
    by_cases he : 1 - x < s
    · rw [if_pos he, shortfall, baseFeeWeight_of_large hb]
      exact max_le_max le_rfl (by linarith)
    · rw [if_neg he]
      exact le_max_left _ _
  by_cases hm : 1 / 4 < s
  · have hs : IsMarked s := ⟨hm, le_of_not_gt hb⟩
    rw [fee, if_neg hb, if_pos hm]
    by_cases hz : feeMode x = .small
    · have he : ¬ (1 - x) / 2 < s := fun he => h ⟨hz, hs, he⟩
      rw [if_pos hz, smallBonus, if_neg he]
      exact le_max_left _ _
    · rw [if_neg hz, ordinaryBonus, baseFeeWeight_of_marked hs]
      exact (min_le_right _ _).trans (max_le_max le_rfl (by linarith))
  · rw [fee, if_neg hb, if_neg hm]
    exact le_max_left _ _

theorem fee_le_negPart_of_not_small {x s : ℝ} (h : feeMode x ≠ .small) :
    fee x s ≤ max 0 (-baseFeeWeight s) :=
  fee_le_negPart_of_not_small_qualifies (fun hq => h hq.1)

private theorem negPart_add_fee_eq {b f : ℝ} (hf : 0 ≤ f) (h : f ≤ max 0 (-b)) :
    max 0 (-(b + f)) + f = max 0 (-b) := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left (neg_nonpos.mpr hb)] at h
    have hfz := le_antisymm h hf
    simp [hfz]
  · have hb' : 0 ≤ -b := neg_nonneg.mpr (le_of_not_ge hb)
    rw [max_eq_right hb'] at h ⊢
    have hsum : 0 ≤ -(b + f) := by linarith only [h]
    rw [max_eq_right hsum]
    linarith

private theorem add_fee_le_posPart {b f : ℝ} (hf : 0 ≤ f) (h : f ≤ max 0 (-b)) :
    b + f ≤ max 0 b := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left (neg_nonpos.mpr hb)] at h
    rw [le_antisymm h hf, add_zero]
    exact le_max_right _ _
  · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge hb))] at h
    exact (show b + f ≤ 0 by linarith only [h]).trans (le_max_left _ _)

theorem rawFeeWeight_negPart_add_fee_of_not_small_qualifies {x s : ℝ}
    (hx : IsMarked x) (h : ¬ SmallFeeQualifies x s) :
    max 0 (-rawFeeWeight x s) + fee x s = max 0 (-baseFeeWeight s) :=
  negPart_add_fee_eq (fee_nonneg hx) (fee_le_negPart_of_not_small_qualifies h)

theorem rawFeeWeight_le_posPart_of_not_small_qualifies {x s : ℝ}
    (hx : IsMarked x) (h : ¬ SmallFeeQualifies x s) :
    rawFeeWeight x s ≤ max 0 (baseFeeWeight s) :=
  add_fee_le_posPart (fee_nonneg hx) (fee_le_negPart_of_not_small_qualifies h)

theorem baseFeeWeight_negPart_le_units {s : ℝ} (hs : 0 < s) :
    max 0 (-baseFeeWeight s) ≤ (priceUnits (1 / 4) s : ℝ) := by
  by_cases hq : s ≤ 1 / 4
  · rw [baseFeeWeight_of_le_quarter hq, priceUnits, if_pos hq, Nat.cast_zero]
    exact max_le le_rfl (by linarith only [hs])
  · by_cases hh : s ≤ 1 / 2
    · have hm : IsMarked s := ⟨lt_of_not_ge hq, hh⟩
      rw [baseFeeWeight_of_marked hm, priceUnits, if_neg hq, if_pos hh, Nat.cast_one]
      exact max_le (by norm_num) (by linarith only [hm.1])
    · have hb : 1 / 2 < s := lt_of_not_ge hh
      rw [baseFeeWeight_of_large hb, priceUnits, if_neg hq, if_neg hh, Nat.cast_ofNat]
      exact max_le (by norm_num) (by linarith only [hb])

/-- Per-item budget in every mode, including the small-mode sign flip. -/
theorem rawFeeWeight_negPart_add_fee_le_units {x s : ℝ} (hx : IsMarked x) (hs : 0 < s) :
    max 0 (-rawFeeWeight x s) + fee x s ≤ (priceUnits (1 / 4) s : ℝ) := by
  by_cases h : SmallFeeQualifies x s
  · have hc : cutWidth x ≤ 2 / 3 := by
      unfold cutWidth
      linarith only [feeMode_eq_small_iff.mp h.1]
    have hf : fee x s ≤ cutWidth x := by
      rw [fee_eq_min_of_small_qualifies h]
      exact min_le_left _ _
    rw [max_eq_left (neg_nonpos.mpr (rawFeeWeight_small_qualifies hx h).1.le), zero_add,
      priceUnits, if_neg (not_le_of_gt h.2.1.1), if_pos h.2.1.2, Nat.cast_one]
    linarith only [hf, hc]
  · rw [rawFeeWeight_negPart_add_fee_of_not_small_qualifies hx h]
    exact baseFeeWeight_negPart_le_units hs

/-- An eligible large item and a qualifying small-mode mark cannot share a feasible row. -/
theorem row_no_eligible_large_of_small_qualifying {I : Instance} {x : ℝ}
    {S : Finset (Label I)} (hcap : (∑ a ∈ S, I.size a) ≤ 1)
    {m b : Label I} (hm : m ∈ S) (hb : b ∈ S) (hq : SmallFeeQualifies x (I.size m))
    (hbig : 1 / 2 < I.size b) : ¬ 1 - x < I.size b := by
  classical
  intro he
  have hne : b ≠ m := by
    intro h
    rw [h] at hbig
    exact (not_lt_of_ge hq.2.1.2) hbig
  have hsub : ({b, m} : Finset (Label I)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hm⟩
  have hvol := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun a _ _ => (I.size_pos a).le)
  rw [Finset.sum_pair hne] at hvol
  linarith only [hvol, hcap, he, hq.2.2, feeMode_eq_small_iff.mp hq.1]

/-- The actual row negative mass `H` plus its total fee `g` is at most three.
Filling the row with virtual positive volume does not contribute to `H`. -/
theorem row_h_add_fee_le_three {I : Instance} {x : ℝ} (hx : IsMarked x)
    (S : Finset (Label I)) (hcap : (∑ a ∈ S, I.size a) ≤ 1) :
    (∑ a ∈ S, max 0 (-rawFeeWeight x (I.size a))) + (∑ a ∈ S, fee x (I.size a)) ≤ 3 := by
  have hbill : (∑ a ∈ S, (units I a : ℝ)) ≤ 3 := by
    rw [← Nat.cast_sum]
    exact_mod_cast row_units_le_three S I.size (1 / 4) le_rfl (fun a _ => I.size_pos a) hcap
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ a ∈ S, (units I a : ℝ) :=
      Finset.sum_le_sum fun a _ => rawFeeWeight_negPart_add_fee_le_units hx (I.size_pos a)
    _ ≤ 3 := hbill

private theorem baseFeeWeight_mem_Icc {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    baseFeeWeight s ∈ Set.Icc (-2 : ℝ) 2 := by
  by_cases hq : s ≤ 1 / 4
  · rw [baseFeeWeight_of_le_quarter hq]
    exact ⟨by linarith only [hs], by linarith only [hq]⟩
  · by_cases hh : s ≤ 1 / 2
    · have hm : IsMarked s := ⟨lt_of_not_ge hq, hh⟩
      rw [baseFeeWeight_of_marked hm]
      exact ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
    · have hb : 1 / 2 < s := lt_of_not_ge hh
      rw [baseFeeWeight_of_large hb]
      exact ⟨by linarith only [hb], by linarith only [hs']⟩

theorem rawFeeWeight_mem_Icc {x s : ℝ} (hx : IsMarked x) (hs : 0 < s) (hs' : s ≤ 1) :
    rawFeeWeight x s ∈ Set.Icc (-2 : ℝ) 2 := by
  have hbase := Set.mem_Icc.mp (baseFeeWeight_mem_Icc hs hs')
  apply Set.mem_Icc.mpr
  constructor
  · change -2 ≤ baseFeeWeight s + fee x s
    exact hbase.1.trans (le_add_of_nonneg_right (fee_nonneg hx))
  · by_cases h : SmallFeeQualifies x s
    · exact (rawFeeWeight_small_qualifies hx h).2.trans (by norm_num)
    · exact (rawFeeWeight_le_posPart_of_not_small_qualifies hx h).trans
        (max_le (by norm_num) hbase.2)

theorem rawFeeWeight_marked_le_one {x s : ℝ} (hx : IsMarked x) (hs : IsMarked s) :
    rawFeeWeight x s ≤ 1 := by
  by_cases h : SmallFeeQualifies x s
  · exact (rawFeeWeight_small_qualifies hx h).2
  · have hb : baseFeeWeight s ≤ 1 := by
      rw [baseFeeWeight_of_marked hs]
      linarith only [hs.2]
    exact (rawFeeWeight_le_posPart_of_not_small_qualifies hx h).trans
      (max_le (by norm_num) hb)

private theorem rawFeeWeight_small_of_le {x s : ℝ} (hm : feeMode x = .small)
    (hs : IsMarked s) (hsx : s ≤ x) : rawFeeWeight x s = 8 * s - 3 := by
  have ht : ¬ (1 - x) / 2 < s := by
    intro h
    linarith only [h, hsx, feeMode_eq_small_iff.mp hm]
  rw [rawFeeWeight, baseFeeWeight_of_marked hs, fee, if_neg (not_lt_of_ge hs.2), if_pos hs.1,
    if_pos hm, smallBonus, if_neg ht, add_zero]

theorem rawFeeWeight_self_small {x : ℝ} (hx : IsMarked x) (hm : feeMode x = .small) :
    rawFeeWeight x x ≤ -(1 / 3 : ℝ) := by
  rw [rawFeeWeight_small_of_le hm hx le_rfl]
  linarith only [feeMode_eq_small_iff.mp hm]

theorem rawFeeWeight_lower_small {x s : ℝ} (hm : feeMode x = .small)
    (hs : IsMarked s) (hsx : s ≤ x) : rawFeeWeight x s ≤ 0 := by
  rw [rawFeeWeight_small_of_le hm hs hsx]
  linarith only [feeMode_eq_small_iff.mp hm, hsx]

theorem rawFeeWeight_lower_middle {x s : ℝ} (hx : IsMarked x) (hm : feeMode x = .middle)
    (hs : IsMarked s) (hsx : s ≤ x) : rawFeeWeight x s ≤ 0 := by
  have hns : feeMode x ≠ .small := by rw [hm]; decide
  have hbase : baseFeeWeight s ≤ 0 := by
    rw [baseFeeWeight_of_marked hs]
    linarith only [(feeMode_eq_middle_iff.mp hm).2, hsx]
  exact (add_fee_le_posPart (fee_nonneg hx) (fee_le_negPart_of_not_small hns)).trans
    (max_le le_rfl hbase)

theorem rawFeeWeight_self_middle {x : ℝ} (hx : IsMarked x) (hm : feeMode x = .middle) :
    rawFeeWeight x x ≤ 0 :=
  rawFeeWeight_lower_middle hx hm hx le_rfl

theorem rawFeeWeight_self_large {x : ℝ} (hx : IsMarked x) : rawFeeWeight x x ≤ 1 :=
  rawFeeWeight_marked_le_one hx hx

end

end BFAbsolute.Rank78
