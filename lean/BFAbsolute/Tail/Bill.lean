import BFShared
import BFAbsolute.Tail.Endpoint
import BFAbsolute.Tail.Join
import Mathlib.Tactic.FieldSimp

namespace BFAbsolute.Tail

open BFShared

private theorem mean_add (I : Instance) (f g : Order I → ℝ) :
    permMean I (fun π => f π + g π) = permMean I f + permMean I g := by
  simp only [permMean, Finset.sum_add_distrib, add_div]

private theorem mean_sub (I : Instance) (f g : Order I → ℝ) :
    permMean I (fun π => f π - g π) = permMean I f - permMean I g := by
  simp only [permMean, Finset.sum_sub_distrib, sub_div]

private theorem mean_mul (I : Instance) (c : ℝ) (f : Order I → ℝ) :
    permMean I (fun π => c * f π) = c * permMean I f := by
  simp only [permMean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_div (I : Instance) (f : Order I → ℝ) (c : ℝ) :
    permMean I (fun π => f π / c) = permMean I f / c := by
  simp only [div_eq_mul_inv, mul_comm _ c⁻¹, mean_mul]

private theorem mean_abs_le_sqrt (I : Instance) (f : Order I → ℝ) :
    permMean I (fun π => |f π|) ≤ Real.sqrt (permMean I (fun π => f π ^ 2)) := by
  let u := permMean I (fun π => |f π|)
  have hp := le_permMean I (fun π => (|f π| - u) ^ 2) 0 (fun π => sq_nonneg _)
  have he : (fun π => (|f π| - u) ^ 2) = fun π => f π ^ 2 - (2 * u) * |f π| + u ^ 2 := by
    funext π
    rw [← sq_abs (f π)]
    ring
  rw [he, mean_add, mean_sub, mean_mul, permMean_const] at hp
  change 0 ≤ permMean I (fun π => f π ^ 2) - 2 * u * u + u ^ 2 at hp
  exact Real.le_sqrt_of_sq_le (by linarith only [hp])

/-- Finite mean bound for the positive part above a possibly negative break. -/
theorem positivePart_mean_le (I : Instance) (f : Order I → ℝ) (d w : ℝ)
    (hcenter : permMean I f = 0) (hsq : permMean I (fun π => f π ^ 2) ≤ w) :
    permMean I (fun π => max (f π - d) 0) ≤ loss d w := by
  have hsq' : permMean I (fun π => (f π - d) ^ 2) ≤ d ^ 2 + w := by
    have h : (fun π => (f π - d) ^ 2) = fun π => f π ^ 2 - (2 * d) * f π + d ^ 2 := by
      funext π
      ring
    rw [h, mean_add, mean_sub, mean_mul, permMean_const, hcenter]
    linarith
  have habs := (mean_abs_le_sqrt I (fun π => f π - d)).trans (Real.sqrt_le_sqrt hsq')
  have he : (fun π => max (f π - d) 0) = fun π => (|f π - d| + (f π - d)) / 2 := by
    funext π
    rcases le_total 0 (f π - d) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
  rw [he, mean_div, mean_add, mean_sub, hcenter, permMean_const, loss]
  linarith

/-- The positive-part part of ABS-T-BILL. Its moment inputs are unconditional
means and the joint variance bound for the original labelled shuffle. -/
theorem cell_saving (I : Instance) (D Z W : Order I → ℝ) (p a e v : ℝ)
    (hjoin : ∀ π,
      let g := guardedCost (opt I : ℝ) p (D π) (Z π)
      let u := volumeCost (opt I : ℝ) (W π)
      (bins I π : ℝ) ≤ g + max (u - g) 0)
    (hD0 : ∀ π, 0 ≤ D π) (hD : permMean I D ≤ e)
    (hZ : permMean I Z = a * (opt I : ℝ)) (hW : permMean I W ≤ 79 / 100 * (opt I : ℝ))
    (hvar : permMean I (fun π =>
      ((Z π + W π / 3 - (a * (opt I : ℝ) + permMean I W / 3)) / (opt I : ℝ)) ^ 2) ≤ v / (opt I : ℝ)) :
    3 / 2 - ratio I ≥ p + a / 2 - endpointCost e ((1 - 79 / 100) / 3 - a - 2 * p) v (1 / (opt I : ℝ)) := by
  let k : ℝ := opt I
  let m := permMean I W
  let f : Order I → ℝ := fun π => (Z π + W π / 3 - (a * k + m / 3)) / k
  let d₀ : ℝ := (1 - 79 / 100) / 3 - a - 2 * p
  let d := d₀ + 1 / k
  let T : Order I → ℝ := fun π => max (f π - d) 0
  have hk : 0 < k := by
    change (0 : ℝ) < (opt I : ℝ)
    exact_mod_cast (opt_spec I).1
  have hc : permMean I f = 0 := by
    dsimp only [f]
    rw [mean_div, mean_sub, mean_add, mean_div, permMean_const, hZ]
    change (a * k + m / 3 - (a * k + m / 3)) / k = 0
    simp
  have ht : permMean I T ≤ loss d (v / k) := positivePart_mean_le I f d (v / k) hc hvar
  have hpt (π : Order I) : (bins I π : ℝ) ≤ guardedCost k p (D π) (Z π) + k / 2 * T π := by
    let g := guardedCost k p (D π) (Z π)
    let u := volumeCost k (W π)
    have he : k / 2 * (f π - d) = u - g + D π + (79 / 100 * k - m) / 6 := by
      dsimp only [f, d, d₀, g, u, guardedCost, volumeCost]
      field_simp [hk.ne']; ring
    have hle : u - g ≤ k / 2 * (f π - d) := by
      rw [he]
      linarith only [hD0 π, hW]
    have hkp : 0 ≤ k / 2 := by positivity
    have hm : max (u - g) 0 ≤ k / 2 * T π :=
      max_le (hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hkp))
        (mul_nonneg hkp (le_max_right _ _))
    exact (hjoin π).trans (add_le_add_left hm g)
  have hsum := permMean_mono I hpt
  change expectedBins I ≤ permMean I (fun π => ((3 / 2 - p) * k + 3 / 2 + D π - Z π / 2) + k / 2 * T π) at hsum
  rw [mean_add, mean_sub, mean_add, permMean_const, mean_div, hZ, mean_mul] at hsum
  have hbase : expectedBins I ≤ (3 / 2 - p) * k + 3 / 2 + e - a * k / 2 + k / 2 * loss d (v / k) :=
    hsum.trans (by linarith only [hD, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ k / 2)])
  have hrat : ratio I ≤ 3 / 2 - p + (3 / 2 + e) / k - a / 2 + loss d (v / k) / 2 := by
    apply (div_le_iff₀ hk).mpr
    convert hbase using 1
    field_simp [hk.ne']; ring
  change p + a / 2 - endpointCost e d₀ v (1 / k) ≤ 3 / 2 - ratio I
  unfold endpointCost
  have hmul : v * (1 / k) = v / k := by ring
  have hmul' : (3 / 2 + e) * (1 / k) = (3 / 2 + e) / k := by ring
  rw [hmul, hmul']
  change p + a / 2 - ((3 / 2 + e) / k + loss d (v / k) / 2) ≤ 3 / 2 - ratio I
  linarith

end BFAbsolute.Tail
