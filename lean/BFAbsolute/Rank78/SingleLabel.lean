import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Rank78

open Set

/-- When the pre-window increment is nonpositive and the marked count
increment nonnegative, the two inner points are convex combinations of the
same two extremes with complementary weights. -/
theorem opposed_corners {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (z : ℝ) {w c : ℝ}
    (hw : w ≤ 0) (hc : 0 ≤ c) : f (z+w+c) + f z ≤ f (z+w) + f (z+c) := by
  have hd : 0 ≤ c - w := by linarith only [hw, hc]
  rcases hd.eq_or_lt with he | hp
  · have hw0 : w = 0 := by linarith only [he, hw, hc]
    have hc0 : c = 0 := by linarith only [he, hw, hc]
    simp [hw0, hc0]
  let a := c / (c-w)
  let b := -w / (c-w)
  have ha : 0 ≤ a := div_nonneg hc hp.le
  have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr hw) hp.le
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div]; exact (div_eq_one_iff_eq hp.ne').2 (by ring)
  have h₁ : a * (z+w) + b * (z+c) = z := by
    dsimp [a,b]
    field_simp [hp.ne']
    <;> ring
  have h₂ : b * (z+w) + a * (z+c) = z+w+c := by
    dsimp [a,b]
    field_simp [hp.ne']
    <;> ring
  have hx := hf.2 (mem_univ (z+w)) (mem_univ (z+c)) ha hb hab
  have hy := hf.2 (mem_univ (z+w)) (mem_univ (z+c)) hb ha (by linarith only [hab])
  simp only [smul_eq_mul, h₁, h₂] at hx hy
  calc
    _ ≤ b*f (z+w) + a*f (z+c) + (a*f (z+w) + b*f (z+c)) := add_le_add hy hx
    _ = (a+b)*f (z+w) + (a+b)*f (z+c) := by ring
    _ = _ := by rw [hab, one_mul, one_mul]

/-- Three actual outcomes for one other label at a fixed time. The fourth
(the window fires but the prefix does not include it) has probability zero. -/
def nestedMean (f : ℝ → ℝ) (z w c t p : ℝ) : ℝ :=
  (1-t)*f z + (t-p)*f (z+w) + p*f (z+w+c)

/-- This is a comparison device, not an assertion that actual memberships
of the same label are independent. -/
def independentMean (f : ℝ → ℝ) (z w c t p : ℝ) : ℝ :=
  (1-p)*((1-t)*f z+t*f (z+w)) + p*((1-t)*f (z+c)+t*f (z+w+c))

theorem nested_le_independent_of_nonpos {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (z : ℝ) {w c t p : ℝ} (hw : w ≤ 0) (hc : 0 ≤ c) (ht : t ≤ 1) (hp : 0 ≤ p) :
    nestedMean f z w c t p ≤ independentMean f z w c t p := by
  have h := opposed_corners hf z hw hc
  have hdiff : independentMean f z w c t p - nestedMean f z w c t p =
      p*(1-t)*(f (z+w) + f (z+c) - (f (z+w+c) + f z)) := by
    unfold nestedMean independentMean
    ring
  have hp' : 0 ≤ p*(1-t) := mul_nonneg hp (sub_nonneg.mpr ht)
  have hm := mul_nonneg hp' (sub_nonneg.mpr h)
  linarith only [hdiff, hm]

/-- For a nonnegative marked weight at most one, the comparison keeps an
independent prefix and inflates the independent window increment to `4-t`.
The zero-window part is compared in its original, unnormalized mass. -/
theorem nested_le_inflated_of_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hmono : Monotone f)
    (z : ℝ) {w t p : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 0 ≤ p) :
    nestedMean f z w 3 t p ≤ independentMean f z w (4-t) t p := by
  have hd : 0 ≤ 1-t := sub_nonneg.mpr ht1
  have ha : z+w+3 ≤ (1-t)*(z+(4-t)) + t*(z+w+(4-t)) := by
    have h := mul_nonneg hd (sub_nonneg.mpr hw1)
    nlinarith only [h]
  have hh := hf.2 (mem_univ (z+(4-t))) (mem_univ (z+w+(4-t))) hd ht0 (by ring)
  simp only [smul_eq_mul] at hh
  have hy := mul_le_mul_of_nonneg_left ((hmono ha).trans hh) hp
  have hmono' : f z ≤ f (z+w) := hmono (le_add_of_nonneg_right hw0)
  have hn := mul_nonneg (mul_nonneg hp hd) (sub_nonneg.mpr hmono')
  have he : (1-p)*((1-t)*f z+t*f (z+w)) - ((1-t)*f z+(t-p)*f (z+w)) =
      p*(1-t)*(f (z+w)-f z) := by ring
  unfold nestedMean independentMean
  linarith only [hy, hn, he]

/-- The self contribution is deterministic after fixing this label's time.
At a fixed unconditioned value of the other contributions, replace its
increment by a Bernoulli one and the safe constant `3+(1-t)u`. -/
theorem self_le_independent {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hmono : Monotone f)
    (z : ℝ) {w u t : ℝ} (hw : w ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (z+w+3) ≤
      (1-t)*f (z+3+(1-t)*u) + t*f (z+w+3+(1-t)*u) := by
  let v := 3+(1-t)*u
  have hp := sub_nonneg.mpr ht1
  have h := hf.2 (mem_univ (z+v)) (mem_univ (z+w+v)) hp ht0 (by ring)
  simp only [smul_eq_mul] at h
  have hle : z + w + 3 ≤ (1-t)*(z+v) + t*(z+w+v) := by
    have hn := mul_nonneg hp (sub_nonneg.mpr hw)
    dsimp [v]
    nlinarith only [hn]
  exact (hmono hle).trans (by dsimp [v] at h ⊢; convert h using 2 <;> ring)

/-- An indicator of failed strict selection is bounded by a shifted hinge.
The nonnegative margin is chosen by the certificate, not by conditioning. -/
theorem failure_le_hinge {x d : ℝ} (hd : 0 < d) :
    (if 0 ≤ x then (1 : ℝ) else 0) ≤ max 0 (x+d) / d := by
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]
    exact (le_div_iff₀ hd).2 (by linarith only [hx, le_max_right 0 (x+d)])
  · rw [if_neg hx]
    exact div_nonneg (le_max_left _ _) hd.le

end BFAbsolute.Rank78
