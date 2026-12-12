import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BFAsymptotic

/-- A discrete unit-mass law with summability stated separately from its sum.
This is a law on complete cycle outcomes, not on a shuffled input. -/
structure CycleLaw (A : Type*) where
  weight : A → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  summable : Summable weight
  total : (∑' a, weight a) = 1

namespace CycleLaw

noncomputable def average {A : Type*} (p : CycleLaw A) (f : A → ℝ) : ℝ := ∑' a, p.weight a * f a

lemma summable_bdd {A : Type*} (p : CycleLaw A) (f : A → ℝ) (K : ℝ)
    (hf : ∀ a, |f a| ≤ K) : Summable (fun a => p.weight a * f a) := by
  apply (p.summable.mul_right K).of_norm_bounded
  intro a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg a)]
  exact mul_le_mul_of_nonneg_left (hf a) (p.nonneg a)

lemma average_const {A : Type*} (p : CycleLaw A) (c : ℝ) : p.average (fun _ => c) = c := by
  simp [average, tsum_mul_right, p.total]

end CycleLaw

private theorem real_exp_affine_remainder (x : ℝ) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hs : (∑ m ∈ Finset.range 2, (x : ℂ)^m / (m.factorial : ℂ)) = (1 : ℂ) + x := by
    simp [Finset.sum_range_succ]
  rw [hs, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  linarith only [le_abs_self (Real.exp x - (1 + x)), h]

private theorem length_sq_le_exp (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    t^2 ≤ (8 / a^2) * Real.exp (a*t/2) := by
  have h0 : 0 ≤ a*t/2 := by positivity
  have h₁ := Real.quadratic_le_exp_of_nonneg h0
  have hh : (a*t/2)^2/2 ≤ Real.exp (a*t/2) := by linarith only [h₁, h0]
  have h2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 / a^2 by positivity)
  have he : (8/a^2) * ((a*t/2)^2/2) = t^2 := by
    field_simp [ha.ne']
    ring
  rwa [he] at h2

/-- L4-MGF-POINT: a single observation with `|Z| ≤ T` has an affine
exponential upper envelope with its quadratic remainder paid by `exp(a T)`. -/
theorem cycle_exp_envelope (a t z θ : ℝ) (ha : 0 < a) (hzt : |z| ≤ t) (hθ : |θ| ≤ a/2) :
    Real.exp (θ*z) ≤ 1 + θ*z + θ^2 * ((8/a^2) * Real.exp (a*t)) := by
  have ht : 0 ≤ t := (abs_nonneg z).trans hzt
  have hξ : |θ*z| ≤ a*t/2 := by
    rw [abs_mul, mul_div_right_comm]
    exact mul_le_mul hθ hzt (abs_nonneg _) (by positivity)
  have hzsq : z^2 ≤ t^2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hzt _
  have hstep := mul_le_mul hzsq (Real.exp_le_exp.mpr hξ) (Real.exp_nonneg _) (sq_nonneg t)
  have hafter := mul_le_mul_of_nonneg_right (length_sq_le_exp a t ha ht) (Real.exp_nonneg (a*t/2))
  have hbound : z^2 * Real.exp |θ*z| ≤ (8/a^2) * Real.exp (a*t) := by
    apply hstep.trans
    simpa only [mul_assoc, ← Real.exp_add, show a*t/2 + a*t/2 = a*t by ring] using hafter
  calc
    _ ≤ 1 + θ*z + (θ*z)^2 * Real.exp |θ*z| := real_exp_affine_remainder _
    _ = 1 + θ*z + θ^2 * (z^2 * Real.exp |θ*z|) := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hbound (sq_nonneg θ)) _

/-- L4-MGF: centered cycle reward, dominated by cycle length with an
exponential moment, has a quadratic log-MGF upper envelope. All sums are
real absolutely convergent sums; a formal zero for a divergent sum is not
used as evidence of centering or boundedness. -/
theorem centered_cycle_mgf {A : Type*} (p : CycleLaw A) (T Z : A → ℝ) (a M θ : ℝ)
    (ha : 0 < a) (hZT : ∀ v, |Z v| ≤ T v)
    (hZ : Summable (fun v => p.weight v * Z v)) (hzero : p.average Z = 0)
    (hT : Summable (fun v => p.weight v * Real.exp (a*T v)))
    (hM : p.average (fun v => Real.exp (a*T v)) ≤ M) (hθ : |θ| ≤ a/2) :
    Summable (fun v => p.weight v * Real.exp (θ*Z v)) ∧
      p.average (fun v => Real.exp (θ*Z v)) ≤ Real.exp ((8*M/a^2)*θ^2) := by
  let c : ℝ := θ^2 * (8/a^2)
  have hab (v : A) : |θ*Z v| ≤ a*T v := by
    rw [abs_mul]
    apply mul_le_mul (hθ.trans _) (hZT v) (abs_nonneg _) ha.le
    linarith
  have hExp : Summable (fun v => p.weight v * Real.exp (θ*Z v)) := by
    apply Summable.of_nonneg_of_le (fun v => mul_nonneg (p.nonneg v) (Real.exp_nonneg _)) _ hT
    intro v
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hab v))) (p.nonneg v)
  have hr := (p.summable.add (hZ.mul_left θ)).add (hT.mul_left c)
  have hcomp (v : A) : p.weight v * Real.exp (θ*Z v) ≤
      p.weight v + θ*(p.weight v * Z v) + c*(p.weight v * Real.exp (a*T v)) := by
    calc
      _ ≤ p.weight v * (1 + θ*Z v + θ^2*((8/a^2)*Real.exp (a*T v))) :=
        mul_le_mul_of_nonneg_left (cycle_exp_envelope a _ _ θ ha (hZT v) hθ) (p.nonneg v)
      _ = _ := by dsimp [c]; ring
  have hsum := hExp.tsum_le_tsum hcomp hr
  rw [(p.summable.add (hZ.mul_left θ)).tsum_add (hT.mul_left c), p.summable.tsum_add (hZ.mul_left θ),
    tsum_mul_left, tsum_mul_left, p.total] at hsum
  change p.average (fun v => Real.exp (θ*Z v)) ≤ 1 + θ*p.average Z +
    c*p.average (fun v => Real.exp (a*T v)) at hsum
  rw [hzero, mul_zero, add_zero] at hsum
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨hExp, hsum.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hM hc) _).trans ?_)⟩
  have he : c*M = (8*M/a^2)*θ^2 := by dsimp [c]; ring
  rw [he, add_comm]
  exact Real.add_one_le_exp _

end BFAsymptotic
