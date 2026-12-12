import BFAbsolute.Cut.Return

namespace BFAbsolute.Prefix

open BFShared BFAbsolute.Cut

noncomputable section

/-- Unspent offline price under quarter pricing. -/
def deficit (I : Instance) : ℝ := (3 / 2) * (opt I : ℝ) - totalPrice I (1 / 4)

theorem deficit_nonneg (I : Instance) : 0 ≤ deficit I :=
  sub_nonneg.mpr (totalPrice_le I _ le_rfl)

/-- The all-prefix error after charging the deterministic part of the deficit. -/
def clipped (I : Instance) (p : ℝ) (π : Order I) : ℝ :=
  max (maxPrefix I π (1 / 4) (4 / 3) - (deficit I - p * (opt I : ℝ))) 0

theorem clipped_nonneg (I : Instance) (p : ℝ) (π : Order I) : 0 ≤ clipped I p π := le_max_right _ _

/-- No selection of a stopping time is involved; the peak covers every prefix. -/
theorem plain_clipped (I : Instance) (p : ℝ) (π : Order I) :
    (bins I π : ℝ) ≤ (3 / 2 - p) * (opt I : ℝ) + 1 + clipped I p π := by
  have h := plain_return I π (1 / 4) (by norm_num) (by norm_num)
  have he : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [he] at h
  have hmax : maxPrefix I π (1 / 4) (4 / 3) - (deficit I - p * (opt I : ℝ)) ≤ clipped I p π :=
    le_max_left _ _
  unfold deficit at hmax
  linarith

noncomputable def driftCost (p : ℝ) : ℝ := (1 / 4 + p / 6) / (1 / 3 - 2 * p)

/-- Reduces the averaging part of ABS-LARGE to the stated zero-pay drift estimate. -/
theorem expected_le_from_clip (I : Instance) (p e : ℝ) (h : permMean I (clipped I p) ≤ e) :
    expectedBins I ≤ (3 / 2 - p) * (opt I : ℝ) + 1 + e := by
  have hm := permMean_mono I (plain_clipped I p)
  change expectedBins I ≤ _ at hm
  have he (c : ℝ) (f : Order I → ℝ) : permMean I (fun π => c + f π) = c + permMean I f := by
    classical
    rw [permMean, Finset.sum_add_distrib, add_div]
    change permMean I (fun _ => c) + permMean I f = _
    rw [permMean_const]
  rw [he] at hm
  linarith

theorem ratio_le_large_of_drift (I : Instance) (hk : 15 ≤ opt I)
    (h : permMean I (clipped I 0) ≤ driftCost 0) : ratio I ≤ 97 / 60 := by
  have hd : driftCost 0 = 3 / 4 := by norm_num [driftCost]
  rw [hd] at h
  have hm := expected_le_from_clip I 0 (3 / 4) h
  have hk' : (15 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (opt I : ℝ) := by linarith
  apply (div_le_iff₀ hpos).mpr
  linarith

/-- Kernel check of the far-price arithmetic at the frozen endpoint. -/
theorem far_margin_at_149 :
    (1 : ℝ) / 100000 < 17 / 1000 - (3 / 2 + driftCost (17 / 1000)) / 149 := by
  norm_num [driftCost]

theorem far_margin {k : ℕ} (hk : 149 ≤ k) :
    (1 : ℝ) / 100000 < 17 / 1000 - (3 / 2 + driftCost (17 / 1000)) / (k : ℝ) := by
  have hc : 0 ≤ (3 / 2 + driftCost (17 / 1000)) := by norm_num [driftCost]
  have hk' : (149 : ℝ) ≤ k := by exact_mod_cast hk
  have hcmp := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 149) hk'
  have hm := mul_le_mul_of_nonneg_left hcmp hc
  simp only [mul_one_div] at hm
  linarith only [far_margin_at_149, hm]

theorem ratio_le_far_of_drift (I : Instance) (hk : 149 ≤ opt I)
    (h : permMean I (clipped I (17 / 1000)) ≤ driftCost (17 / 1000)) : ratio I ≤ 149999 / 100000 := by
  let p : ℝ := 17 / 1000
  let c : ℝ := 3 / 2 + driftCost p
  have h149 : (149 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (opt I : ℝ) := by linarith
  have hm := expected_le_from_clip I p (driftCost p) h
  have hr : ratio I ≤ 3 / 2 - p + c / (opt I : ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    dsimp only [c]
    rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  have hn : (1 : ℝ) / 100000 < p - c / (opt I : ℝ) := far_margin hk
  linarith

end

end BFAbsolute.Prefix
