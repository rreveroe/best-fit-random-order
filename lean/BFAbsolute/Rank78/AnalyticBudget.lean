import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BFAbsolute.Rank78

/-- The retained deficit is linear in the input scale only on the large
analytic branch. `k < 200*D` is the exact integer branch test. -/
theorem large_deficit_retained_budget {k D : ℕ} (hk : 600 ≤ k) (hD : k < 200 * D) :
    let R := k / 200 + 1
    4 ≤ R ∧ R ≤ D ∧ (k : ℝ) / 200 < R ∧ (R : ℝ) ≤ (k : ℝ) / 150 := by
  let R := k / 200 + 1
  have hlo : k < 200 * R := by dsimp [R]; omega
  have hhi : 150 * R ≤ k := by dsimp [R]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [R]
    omega
  · dsimp [R]
    omega
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 200)).2
    have h : (k : ℝ) < 200 * (R : ℝ) := by exact_mod_cast hlo
    linarith only [h]
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 150)).2
    have h : (150 : ℝ) * (R : ℝ) ≤ k := by exact_mod_cast hhi
    linarith only [h]

/-- Exact final six-unit comparison on the small-deficit analytic tail.
The probabilistic estimate giving `z ≤ 64/5 - 11k/500` is separate. -/
theorem analytic_small_margin {k : ℕ} (hk : 600 ≤ k) {z : ℝ}
    (hz : z ≤ 64 / 5 - 11 * (k : ℝ) / 500) : z ≤ -6 * (k : ℝ) / 20000 := by
  have h : (600 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [h,hz]

/-- The retained deficit pays much more than a fixed four-unit penalty on
this branch, a fact needed to get a uniform ratio at unbounded scales. -/
theorem analytic_large_margin {k D : ℕ} (hk : 600 ≤ k) (hD : k < 200 * D) {z : ℝ}
    (hz : z ≤ 11 - 3 * (↑(k / 200 + 1 : ℕ) : ℝ)) : z ≤ -6 * (k : ℝ) / 20000 := by
  obtain ⟨hR, _, hlow, _⟩ := large_deficit_retained_budget hk hD
  have hR' : (4 : ℝ) ≤ (↑(k / 200 + 1 : ℕ) : ℝ) := by exact_mod_cast hR
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  linarith only [hz, hR', hlow, hkn]

/-- On the finite large-deficit branch the exponential peak bound uses
`47/40`; the resulting margin satisfies the strengthened, not the old,
rational threshold at the worst endpoint. -/
theorem finite_large_margin {k : ℕ} (hk : k ≤ 599) {z : ℝ}
    (hz : z ≤ 40 / 7 - 6) : z ≤ -6 * (k : ℝ) / 20000 := by
  have h : (k : ℝ) ≤ 599 := by exact_mod_cast hk
  linarith only [h,hz]

end BFAbsolute.Rank78
