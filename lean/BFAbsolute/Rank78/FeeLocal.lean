import BFAbsolute.Rank78.Base

namespace BFAbsolute.Rank78

noncomputable section

/-- The three modes are fixed by size; they never depend on arrival order. -/
inductive FeeMode where
  | small | middle | large
  deriving DecidableEq

def cutWidth (x : ℝ) : ℝ := 8 * x - 2

def feeMode (x : ℝ) : FeeMode :=
  if x ≤ 1 / 3 then .small else if x ≤ 3 / 8 then .middle else .large

def shortfall (y : ℝ) : ℝ := max 0 (6 - 8 * y)

def ordinaryBonus (x s : ℝ) : ℝ := min (cutWidth x) (max 0 (3 - 8 * s))

def smallBonus (x s : ℝ) : ℝ := if (1 - x) / 2 < s then min (cutWidth x) (4 - 8 * s) else 0

def fee (x s : ℝ) : ℝ :=
  if 1 / 2 < s then (if 1 - x < s then shortfall s else 0)
  else if 1 / 4 < s then (if feeMode x = .small then smallBonus x s else ordinaryBonus x s)
  else 0

theorem shortfall_le_width {x y : ℝ} (hx : IsMarked x) (hy : 1 - x ≤ y) :
    shortfall y ≤ cutWidth x := by
  unfold shortfall cutWidth
  exact max_le (by linarith only [hx.1]) (by linarith only [hy])

theorem shortfall_antitone : Antitone shortfall := by
  intro s t h
  exact max_le (le_max_left _ _) ((by linarith only [h] : 6 - 8 * t ≤ 6 - 8 * s).trans (le_max_right _ _))

theorem fee_nonneg {x s : ℝ} (hx : IsMarked x) : 0 ≤ fee x s := by
  have hc : 0 ≤ cutWidth x := by unfold cutWidth; linarith only [hx.1]
  by_cases hbig : 1 / 2 < s
  · by_cases hc' : 1 - x < s
    · rw [fee, if_pos hbig, if_pos hc']
      exact le_max_left _ _
    · rw [fee, if_pos hbig, if_neg hc']
  · have hhalf : s ≤ 1 / 2 := le_of_not_gt hbig
    by_cases hm : 1 / 4 < s
    · by_cases hz : feeMode x = .small
      · rw [fee, if_neg hbig, if_pos hm, if_pos hz, smallBonus]
        split
        · exact le_min hc (by linarith only [hhalf])
        · exact le_rfl
      · rw [fee, if_neg hbig, if_pos hm, if_neg hz, ordinaryBonus]
        exact le_min hc (le_max_left _ _)
    · rw [fee, if_neg hbig, if_neg hm]

theorem large_core_charge {x s y : ℝ} (hs : 1 / 2 < s) (hq : 1 - x < s) (hsy : s ≤ y) :
    shortfall y ≤ fee x s := by
  rw [fee, if_pos hs, if_pos hq]
  exact shortfall_antitone hsy

private theorem small_charge_one {x a b y : ℝ} (hx : IsMarked x) (ha : IsMarked a) (hb : IsMarked b)
    (ha' : (1 - x) / 2 < a) (hy : 1 - x ≤ y) (hab : a + b ≤ y) (hm : feeMode x = .small) :
    shortfall y ≤ fee x a := by
  rw [fee, if_neg (not_lt_of_ge ha.2), if_pos ha.1, if_pos hm, smallBonus, if_pos ha']
  apply le_min (shortfall_le_width hx hy)
  apply max_le
  · linarith only [ha.2]
  · linarith only [hb.1, hab]

/-- Clipping each nonnegative component at `c` still covers a request bounded
both by `c` and by the sum. -/
theorem le_clipped_sum {c a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hz : z ≤ c) (hab : z ≤ a + b) : z ≤ min c a + min c b := by
  by_cases h₁ : c ≤ a
  · rw [min_eq_left h₁]
    have h := le_min hc hb
    linarith only [h, hz]
  by_cases h₂ : c ≤ b
  · rw [min_eq_left h₂]
    have h := le_min hc ha
    linarith only [h, hz]
  rw [min_eq_right (le_of_not_ge h₁), min_eq_right (le_of_not_ge h₂)]
  exact hab

/-- The chosen fees cover a whole two-marked core in every mode. These
are fees on the actual labels of the core, not an extra per-bin allowance. -/
theorem two_marked_core_charge {x a b y : ℝ} (hx : IsMarked x) (ha : IsMarked a) (hb : IsMarked b)
    (hcore : 1 - x < a + b) (hload : a + b ≤ y) : shortfall y ≤ fee x a + fee x b := by
  have hy : 1 - x ≤ y := hcore.le.trans hload
  by_cases hm : feeMode x = .small
  · by_cases ha' : (1 - x) / 2 < a
    · exact (small_charge_one hx ha hb ha' hy hload hm).trans (le_add_of_nonneg_right (fee_nonneg hx))
    · have hb' : (1 - x) / 2 < b := by
        have ha'' := le_of_not_gt ha'
        linarith only [hcore, ha'']
      have hba : b + a ≤ y := by simpa only [add_comm] using hload
      exact (small_charge_one hx hb ha hb' hy hba hm).trans (le_add_of_nonneg_left (fee_nonneg hx))
  rw [fee, if_neg (not_lt_of_ge ha.2), if_pos ha.1, if_neg hm,
    fee, if_neg (not_lt_of_ge hb.2), if_pos hb.1, if_neg hm, ordinaryBonus, ordinaryBonus]
  have hc : 0 ≤ cutWidth x := by unfold cutWidth; linarith only [hx.1]
  refine le_clipped_sum (le_max_left _ _) (le_max_left _ _) hc (shortfall_le_width hx hy) ?_
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact (by linarith only [hload] : 6 - 8 * y ≤ (3 - 8 * a) + (3 - 8 * b)).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

end

end BFAbsolute.Rank78
