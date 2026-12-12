import BFAbsolute.Cert.Rounding
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace BFAbsolute.Cert

/-- Lower enclosure of `D * (u/D)^(i+1)`, using integer division at every step. -/
def powerFloor (D u : ℕ) : ℕ → ℕ
  | 0 => u
  | i + 1 => powerFloor D u i * u / D

def negLogLower (D u terms : ℕ) : ℕ :=
  ∑ i ∈ Finset.range terms, powerFloor D u i / (i + 1)

private theorem cast_natDiv_le (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  have h : (0 : ℝ) < b := by exact_mod_cast hb
  apply (le_div_iff₀ h).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem powerFloor_le (D u : ℕ) (hD : 0 < D) (i : ℕ) :
    (powerFloor D u i : ℝ) / D ≤ ((u : ℝ) / D) ^ (i + 1) := by
  induction i with
  | zero => simp [powerFloor]
  | succ i ih =>
    have h := div_le_div_of_nonneg_right (cast_natDiv_le (powerFloor D u i * u) D hD) (Nat.cast_nonneg D)
    calc
      (powerFloor D u (i + 1) : ℝ) / D ≤ ((powerFloor D u i : ℝ) * u / D) / D := by
        simpa only [powerFloor, Nat.cast_mul] using h
      _ = ((powerFloor D u i : ℝ) / D) * ((u : ℝ) / D) := by ring
      _ ≤ ((u : ℝ) / D) ^ (i + 1) * ((u : ℝ) / D) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := (pow_succ _ _).symm

/-- The floor-recursion and floor-term sum give a rigorous lower enclosure of
`-log(1-u/D)`. The endpoint script takes exactly thirteen terms. -/
theorem negLogLower_le (D u terms : ℕ) (hD : 0 < D) (hu : u < D) :
    (negLogLower D u terms : ℝ) / D ≤ -Real.log (1 - (u : ℝ) / D) := by
  let x : ℝ := (u : ℝ) / D
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x < 1 := (div_lt_one hD').mpr (by exact_mod_cast hu)
  have hseries := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx0])
  have hs := hseries.summable.sum_le_tsum (Finset.range terms) (fun i _ => by positivity)
  rw [hseries.tsum_eq] at hs
  refine (le_trans ?_ hs)
  have he : (negLogLower D u terms : ℝ) / D =
      ∑ i ∈ Finset.range terms, ((powerFloor D u i / (i + 1) : ℕ) : ℝ) / D := by
    simp only [negLogLower, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  have h := div_le_div_of_nonneg_right (cast_natDiv_le (powerFloor D u i) (i + 1) (by omega)) hD'.le
  simp only [Nat.cast_succ] at h
  calc
    _ ≤ ((powerFloor D u i : ℝ) / ((i : ℝ) + 1)) / D := h
    _ = ((powerFloor D u i : ℝ) / D) / ((i : ℝ) + 1) := by ring
    _ ≤ x ^ (i + 1) / ((i : ℝ) + 1) := div_le_div_of_nonneg_right (powerFloor_le D u hD i) (by positivity)

/-- Upper enclosure of the positive denominator in the tilt inequality.
After two exact terms, bound the remaining reciprocal coefficients by `1/3`. -/
theorem negLog_one_sub_le_geometric {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - x)) := by
  have hseries := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg h0])
  have hgeom := (hasSum_geometric_of_lt_one h0 h1).mul_left (x ^ 3 / 3)
  have htail := (summable_nat_add_iff 2).mpr hseries.summable
  have hle (n : ℕ) : x ^ (n + 2 + 1) / ((↑(n + 2) : ℝ) + 1) ≤ (x ^ 3 / 3) * x ^ n := by
    have hden : (3 : ℝ) ≤ (↑(n + 2) : ℝ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ x ^ (n + 2 + 1) / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = _ := by rw [show n + 2 + 1 = 3 + n by omega, pow_add]; ring
  have hrest := htail.tsum_le_tsum hle hgeom.summable
  rw [hgeom.tsum_eq] at hrest
  have hs := hseries.summable.sum_add_tsum_nat_add 2
  rw [hseries.tsum_eq] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_add, div_one, pow_one] at hs
  have hcoef : x ^ 3 / 3 * (1 - x)⁻¹ = x ^ 3 / (3 * (1 - x)) := by
    field_simp [(sub_pos.mpr h1).ne']
  rw [hcoef] at hrest
  linarith only [hs, hrest]

theorem tiltDenominator_le : -Real.log (5 / 6 : ℝ) ≤ 1 / 6 + 1 / (2 * 6 ^ 2) + 1 / (3 * 6 ^ 2 * (6 - 1)) := by
  have h := negLog_one_sub_le_geometric (x := (1 : ℝ) / 6) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The rational upper enclosure of the positive tilt denominator for theta=6. -/
noncomputable def tiltUpper : ℝ := 1 / 6 + 1 / (2 * 6 ^ 2) + 1 / (3 * 6 ^ 2 * (6 - 1))

/-- Combining directed arithmetic: a nonnegative lower log numerator may be
divided by the upper tilt denominator. The last premise is the entropy step,
not a claim about rounding. -/
theorem checked_rate_le (D U len : ℕ) (T entropy μ : ℝ)
    (hD : 0 < D) (hU : 0 < U) (hUD : U ≤ D)
    (hT : 0 < T) (hbound : T ≤ (U : ℝ) / D)
    (hnum : 0 ≤ (negLogLower D (D - U) 13 : ℝ) / D - entropy)
    (htransfer : (-Real.log T - entropy) / (-Real.log (5 / 6 : ℝ)) ≤ μ) :
    ((negLogLower D (D - U) 13 : ℝ) / D - entropy) / (tiltUpper * len) ≤ μ / len := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlt : D - U < D := by omega
  have hlog := negLogLower_le D (D - U) 13 hD hlt
  have he : 1 - ((D - U : ℕ) : ℝ) / D = (U : ℝ) / D := by
    rw [Nat.cast_sub hUD]
    field_simp [hD'.ne']; ring
  rw [he] at hlog
  have hmon := Real.log_le_log hT hbound
  have hn : (negLogLower D (D - U) 13 : ℝ) / D - entropy ≤ -Real.log T - entropy := by
    linarith only [hlog, hmon]
  have hp : 0 < -Real.log (5 / 6 : ℝ) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hd : -Real.log (5 / 6 : ℝ) ≤ tiltUpper := tiltDenominator_le
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg len)
  exact (div_le_div_of_nonneg_left hnum hp hd).trans ((div_le_div_of_nonneg_right hn hp.le).trans htransfer)

end BFAbsolute.Cert
