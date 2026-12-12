import BFAbsolute.Prefix.Augment

namespace BFAbsolute.Prefix

open BFShared

/-- A sharper certified per-row envelope gives the corresponding clipped drift
estimate without changing the augmented sample space or the prefix clock. -/
theorem clipped_drift_of_envelope (I : Instance) {p B : ℝ} (env : SquareEnvelope I ((opt I : ℝ) * B))
    (hp : 0 ≤ p) (hp' : p ≤ 3 / 100) (hbudget : p * (opt I : ℝ) ≤ deficit I) :
    permMean I (clipped I p) ≤ (B + p / 6) / (1 / 3 - 2 * p) := by
  let k : ℝ := opt I
  let c : ℝ := 1 / 3 - 2 * p
  let a : ℝ := B + p / 6
  let C := c * k
  have hc : 0 < c := by dsimp [c]; linarith
  have hk : 0 < k := by
    change (0 : ℝ) < (opt I : ℝ)
    exact_mod_cast (opt_spec I).1
  have hC : 0 < C := mul_pos hc hk
  have h_eps (ε : ℝ) (hε : 0 < ε) : permMean I (clipped I p) ≤ (k * a + ε) / C := by
    obtain ⟨v, d, hd, hdeb, hy, hsq, _⟩ := augment_with_envelope I env p ε hp hbudget hε
    let y := liftIncrement (raw I) d
    have hneg : (∑ i, y i) < 0 := by
      have hcl : 0 < (1 / 6 : ℝ) - p := by linarith
      exact hy.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hcl) hk)
    have hden : C ≤ -2 * ∑ i, y i := by
      change (1 / 3 - 2 * p) * k ≤ -2 * ∑ i, y i
      change (∑ i, y i) ≤ -(1 / 6 - p) * k at hy
      nlinarith only [hy]
    have hDrift := fin_negative_drift (I.n_pos.trans_le (Nat.le_add_right I.n v)) y hneg
    calc
      _ ≤ _ := clipped_mean_le_augmented_peak I p v d hd hdeb.le
      _ ≤ (∑ i, y i ^ 2) / (-2 * ∑ i, y i) := hDrift
      _ ≤ (∑ i, y i ^ 2) / C := div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) hC hden
      _ ≤ (k * a + ε) / C := div_le_div_of_nonneg_right (by
        change _ ≤ k * (B + p / 6) + ε
        linarith only [hsq]) hC.le
  have hbase : (a / c) * C = k * a := by
    change (a / c) * (c * k) = k * a
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_comm]
  change permMean I (clipped I p) ≤ a / c
  by_contra! hbad
  let ε := (permMean I (clipped I p) - a / c) * C / 2
  have hpos := mul_pos (sub_pos.mpr hbad) hC
  have hε : 0 < ε := half_pos hpos
  have hmul := (le_div_iff₀ hC).mp (h_eps ε hε)
  dsimp only [ε] at hmul
  nlinarith only [hmul, hbase, hpos]

/-- ABS-DRIFT: the clipped prefix error costs at most `driftCost p`, independently
of how finely the fixed physical input is fragmented. -/
theorem clipped_drift (I : Instance) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3 / 100)
    (hbudget : p * (opt I : ℝ) ≤ deficit I) : permMean I (clipped I p) ≤ driftCost p := by
  obtain ⟨env⟩ := quarter_envelope I
  exact clipped_drift_of_envelope I env hp hp' hbudget

end BFAbsolute.Prefix

namespace BFAbsolute.Head

open BFShared BFAbsolute.Prefix

/-- ABS-LARGE: the additive intermediate bound, uniform over inputs. -/
theorem large_opt (I : Instance) : expectedBins I ≤ (3 / 2 : ℝ) * (opt I : ℝ) + 7 / 4 := by
  have h := clipped_drift I (p := 0) le_rfl (by norm_num) (by simpa using deficit_nonneg I)
  have he := expected_le_from_clip I 0 (driftCost 0) h
  norm_num [driftCost] at he ⊢
  linarith only [he]

theorem large_opt_ratio (I : Instance) (h : 15 ≤ opt I) : ratio I ≤ (97 / 60 : ℝ) := by
  exact ratio_le_large_of_drift I h
    (clipped_drift I (p := 0) le_rfl (by norm_num) (by simpa using deficit_nonneg I))

end BFAbsolute.Head

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix

/-- ABS-T-FAR: applies only to instances whose actual deficit funds the far policy. -/
theorem far_saving (I : Instance) (hA : (17 / 1000 : ℝ) * (opt I : ℝ) ≤ deficit I) :
    (3 / 2 : ℝ) - ratio I ≥ 17 / 1000 - (3 / 2 + driftCost (17 / 1000)) / (opt I : ℝ) := by
  let p : ℝ := 17 / 1000
  have hd := clipped_drift I (p := p) (by norm_num [p]) (by norm_num [p]) hA
  have he := expected_le_from_clip I p (driftCost p) hd
  have hk : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
  have hb : ratio I ≤ 3 / 2 - p + (3 / 2 + driftCost p) / (opt I : ℝ) := by
    apply (div_le_iff₀ hk).mpr
    rw [add_mul, div_mul_cancel₀ _ hk.ne']
    linarith only [he]
  change 3 / 2 - ratio I ≥ p - (3 / 2 + driftCost p) / (opt I : ℝ)
  linarith only [hb]

theorem far_ratio_from_149 (I : Instance) (hk : 149 ≤ opt I)
    (hA : (17 / 1000 : ℝ) * (opt I : ℝ) ≤ deficit I) : ratio I ≤ 149999 / 100000 := by
  linarith only [far_saving I hA, far_margin hk]

end BFAbsolute.Tail
