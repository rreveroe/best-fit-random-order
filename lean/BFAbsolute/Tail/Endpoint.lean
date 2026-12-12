import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BFAbsolute.Tail

/-- Upper bound on the mean positive part of a centered variable, with break `d`
and variance bounded by `w`. Only the analytic expression is used here. -/
noncomputable def loss (d w : ℝ) : ℝ := (Real.sqrt (d ^ 2 + w) - d) / 2

theorem loss_mono_variance (d : ℝ) {w w' : ℝ} (h : w ≤ w') : loss d w ≤ loss d w' := by
  have hs := Real.sqrt_le_sqrt (add_le_add_left h (d ^ 2))
  unfold loss
  linarith

private theorem sqrt_shift_le (d w δ : ℝ) (hw : 0 ≤ w) (hδ : 0 ≤ δ) :
    Real.sqrt ((d + δ) ^ 2 + w) ≤ Real.sqrt (d ^ 2 + w) + δ := by
  have hc : 0 ≤ d ^ 2 + w := add_nonneg (sq_nonneg d) hw
  have hd : d ≤ Real.sqrt (d ^ 2 + w) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hw)
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) hδ, ?_⟩
  nlinarith only [Real.sq_sqrt hc, mul_le_mul_of_nonneg_right hd hδ]

theorem loss_antitone_break {d d' w : ℝ} (hd : d ≤ d') (hw : 0 ≤ w) :
    loss d' w ≤ loss d w := by
  have hs := sqrt_shift_le d w (d' - d) hw (sub_nonneg.mpr hd)
  rw [add_sub_cancel] at hs
  unfold loss
  linarith

theorem loss_drop_le {d d' w : ℝ} (hd : d ≤ d') (hw : 0 ≤ w) :
    loss d w ≤ loss d' w + (d' - d) := by
  have hs := sqrt_shift_le (-d') w (d' - d) hw (sub_nonneg.mpr hd)
  have he : ((-d') + (d' - d)) ^ 2 + w = d ^ 2 + w := by ring
  rw [he, neg_sq] at hs
  unfold loss
  linarith

/-- The cost with guard constant `3/2` and fixed adverse parameters `e`, `d₀`, `v`.
In the actual policy the break has slope `2 * (3/2 - 1) = 1`. -/
noncomputable def endpointCost (e d₀ v x : ℝ) : ℝ :=
  (3 / 2 + e) * x + loss (d₀ + x) (v * x) / 2

/-- ABS-T-END: the combined cost, not the break in isolation, is largest at the
largest reciprocal scale. This statement includes negative breaks and zero variance. -/
theorem endpoint_dominates {e v : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) (d₀ : ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : endpointCost e d₀ v x ≤ endpointCost e d₀ v y := by
  have hdrop := loss_drop_le (w := v * x) (add_le_add_left hxy d₀) (mul_nonneg hv hx)
  have hvar := loss_mono_variance (d₀ + y) (mul_le_mul_of_nonneg_left hxy hv)
  have hd : loss (d₀ + x) (v * x) ≤ loss (d₀ + y) (v * y) + (y - x) := by
    linarith
  unfold endpointCost
  nlinarith only [hd, hxy, mul_nonneg he (sub_nonneg.mpr hxy)]

theorem endpoint_to_scale {e v : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) (d₀ : ℝ)
    {K k : ℕ} (hK : 0 < K) (h : K ≤ k) :
    endpointCost e d₀ v (1 / (k : ℝ)) ≤ endpointCost e d₀ v (1 / (K : ℝ)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast h
  exact endpoint_dominates he hv d₀ (one_div_nonneg.mpr (Nat.cast_nonneg k))
    (one_div_le_one_div_of_le hK' hk')

end BFAbsolute.Tail
