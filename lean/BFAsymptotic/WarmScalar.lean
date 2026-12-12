import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BFAsymptotic

private theorem scalar_low_poly (y : ℝ) (hy : 0 ≤ y) (hb : y ≤ 3/11) :
    0 ≤ 30 - 130*y + 180*y^2 - 390*y^3 := by
  have hh : 0 ≤ 130 - 180*(y + 3/11) + 390*(y^2 + y*(3/11) + (3/11)^2) := by
    have hp : 0 ≤ y * (3/11 : ℝ) := mul_nonneg hy (by norm_num)
    nlinarith only [hb, sq_nonneg y, hp]
  have hm := mul_nonneg (sub_nonneg.mpr hb) hh
  have hid : 30 - 130*y + 180*y^2 - 390*y^3 = 30/1331 +
      (3/11-y)*(130 - 180*(y+3/11) + 390*(y^2 + y*(3/11) + (3/11)^2)) := by ring
  rw [hid]
  exact add_nonneg (by norm_num) hm

private theorem scalar_high_poly (y : ℝ) (hb : 3/11 ≤ y) :
    0 ≤ 2 - 14*y + 18*y^2 + 24*y^3 := by
  let z := y - 3/11
  have hz : 0 ≤ z := sub_nonneg.mpr hb
  have hid : 2 - 14*y + 18*y^2 + 24*y^3 = 10/1331 + (142/121)*z + (414/11)*z^2 + 24*z^3 := by
    dsimp [z]
    ring
  rw [hid]
  exact add_nonneg (add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hz))
    (mul_nonneg (by norm_num) (pow_nonneg hz 2))) (mul_nonneg (by norm_num) (pow_nonneg hz 3))

/-- U1-SCAL. The universal scalar estimate for the 13/10 coefficient,
separate from the random-order bound that produces the two matching terms. -/
theorem warm_scalar (A y : ℝ) (hy : 0 ≤ y) (hb : A + 3*y ≤ 1) :
    7*A + 13*y - 3 ≤ 10 * max A ((A + 3*y^2) / (2 + 3*y^2)) := by
  by_cases hd : 13*y - 3 ≤ 3*A
  · calc
      7*A + 13*y - 3 ≤ 10*A := by linarith
      _ ≤ 10 * max A ((A + 3*y^2) / (2 + 3*y^2)) := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hcoef : 0 ≤ 4+21*y^2 := by linarith [sq_nonneg y]
  have hpoly : 0 ≤ 6 - 26*y + 39*y^2 - 39*y^3 - (4+21*y^2)*A := by
    by_cases hh : y ≤ 3/11
    · have hA : A ≤ (13*y-3)/3 := by linarith
      have hm := mul_le_mul_of_nonneg_left hA hcoef
      nlinarith only [hm, scalar_low_poly y hy hh]
    · have hA : A ≤ 1-3*y := by linarith
      have hm := mul_le_mul_of_nonneg_left hA hcoef
      nlinarith only [hm, scalar_high_poly y (le_of_not_ge hh)]
  have hden : 0 < 2+3*y^2 := by linarith [sq_nonneg y]
  calc
    7*A + 13*y - 3 ≤ 10 * ((A + 3*y^2) / (2 + 3*y^2)) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hden).2
      nlinarith only [hpoly]
    _ ≤ 10 * max A ((A + 3*y^2) / (2 + 3*y^2)) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- U1-COMBINE. Once the matching bound is proved, the exact box identity
and the restricted packing budget give the advertised main term. The
matching deficit is explicit; no expectation or rate is assumed silently. -/
theorem warm_bound_from_matching (s ell a b D U P d B err : ℝ)
    (hs : 0 < s) (hb : 0 ≤ b) (hal : a ≤ ell) (hab : a + 3*b ≤ s)
    (hD : ell + (s-a-b)/2 ≤ D)
    (hP : P ≤ 1)
    (hU : s * max (a/s) (((a/s) + 3*(b/s)^2) / (2 + 3*(b/s)^2)) - err ≤ U)
    (hbook : 2*B + U = 2*ell + 2*d + s + P) :
    B ≤ (13/10)*D + d + (err+1)/2 := by
  have hA : a/s + 3*(b/s) ≤ 1 := by
    rw [← mul_div_assoc, ← add_div]
    exact (div_le_iff₀ hs).2 (by simpa using hab)
  have h := warm_scalar (a/s) (b/s) (div_nonneg hb hs.le) hA
  have hm := mul_le_mul_of_nonneg_left h hs.le
  have hleft : s * (7*(a/s) + 13*(b/s) - 3) = 7*a + 13*b - 3*s := by
    calc
      _ = 7*((a/s)*s) + 13*((b/s)*s) - 3*s := by ring
      _ = _ := by simp [hs.ne']
  rw [hleft, mul_left_comm s 10] at hm
  linarith only [hm, hU, hbook, hP, hal, hD]

end BFAsymptotic
