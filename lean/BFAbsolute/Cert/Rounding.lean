import BFShared
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Cert

/-- Integer ceiling on a nonzero denominator, as used in the negative-tilt recursion. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_mul_ceilDiv (a b : ℕ) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  have hrem := Nat.mod_lt (a + b - 1) hb
  omega

/-- An upper enclosure for square roots of nonnegative rationals. It uses floor
before the natural square root, then adds one, exactly in that order. -/
noncomputable def sqrtUpper (a b D : ℕ) : ℝ := ((Nat.sqrt (a * D * D / b) : ℝ) + 1) / (D : ℝ)

theorem sqrt_le_sqrtUpper (a b D : ℕ) (hb : 0 < b) (hD : 0 < D) :
    Real.sqrt ((a : ℝ) / b) ≤ sqrtUpper a b D := by
  let m := a * D * D
  let j := Nat.sqrt (m / b) + 1
  have h : m / b < j ^ 2 := Nat.lt_succ_sqrt' _
  have hnat : m < j ^ 2 * b := (Nat.div_lt_iff_lt_mul hb).mp h
  have hreal : (a : ℝ) * (D : ℝ) * (D : ℝ) < (j : ℝ) ^ 2 * (b : ℝ) := by
    change a * D * D < j ^ 2 * b at hnat
    exact_mod_cast hnat
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hej : sqrtUpper a b D = (j : ℝ) / (D : ℝ) := by simp [sqrtUpper, j, m]
  rw [hej]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have he : (j : ℝ) ^ 2 = ((j : ℝ) / (D : ℝ)) ^ 2 * ((D : ℝ) * (D : ℝ)) := by
    field_simp [hD'.ne']
  rw [he, mul_comm _ (b : ℝ), ← mul_assoc, mul_assoc (a : ℝ)] at hreal
  have hr := lt_of_mul_lt_mul_right hreal (by positivity : 0 ≤ (D : ℝ) * (D : ℝ))
  exact (div_le_iff₀ hb').mpr (by linarith)

section Tilt

variable {A S : Type*} [Fintype A]

/-- Five on a hit and six otherwise; with denominator six this is the frozen tilt 5/6. -/
def hitNumerator (hit : Bool) : ℕ := if hit then 5 else 6

/-- Backward transform for a finite transition table, before directed rounding.
`count a / n` is the input symbol weight. -/
noncomputable def transform (count : A → ℕ) (n : ℕ) (step : S → A → S × Bool) : ℕ → S → ℝ
  | 0, _ => 1
  | i + 1, s =>
    (∑ a, (↑(count a * hitNumerator (step s a).2) : ℝ) * transform count n step i (step s a).1) / (6 * (n : ℝ))

/-- Implementable integer recurrence; every division is upward-rounded. -/
def transformUp (count : A → ℕ) (n D : ℕ) (step : S → A → S × Bool) : ℕ → S → ℕ
  | 0, _ => D
  | i + 1, s =>
    ceilDiv (∑ a, (count a * hitNumerator (step s a).2) * transformUp count n D step i (step s a).1) (6 * n)

/-- ABS-T-ROUND-TRANSFORM. No property of the transition table is assumed here:
decoding the table as the waiting-word automaton is a distinct obligation. -/
theorem transform_le_transformUp (count : A → ℕ) (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
    (step : S → A → S × Bool) (i : ℕ) (s : S) :
    transform count n step i s ≤ (transformUp count n D step i s : ℝ) / (D : ℝ) := by
  have hn' : (0 : ℝ) < 6 * (n : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hn)
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  induction i generalizing s with
  | zero => simp [transform, transformUp, hD'.ne']
  | succ i ih =>
    let weight (a : A) := count a * hitNumerator (step s a).2
    let w := ∑ a, weight a * transformUp count n D step i (step s a).1
    have h := le_mul_ceilDiv w (6 * n) (by omega)
    have hr : (w : ℝ) ≤ (6 * (n : ℝ)) * (ceilDiv w (6 * n) : ℝ) := by exact_mod_cast h
    rw [transform, transformUp]
    apply (div_le_iff₀ hn').mpr
    have hs : (∑ a, (weight a : ℝ) * transform count n step i (step s a).1) ≤ (w : ℝ) / (D : ℝ) := by
      calc
        _ ≤ ∑ a, (weight a : ℝ) * ((transformUp count n D step i (step s a).1 : ℝ) / (D : ℝ)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (step s a).1) (Nat.cast_nonneg _)
        _ = _ := by
          simp only [w, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    calc
      _ ≤ (w : ℝ) / (D : ℝ) := hs
      _ ≤ ((6 * (n : ℝ)) * (ceilDiv w (6 * n) : ℝ)) / (D : ℝ) := div_le_div_of_nonneg_right hr hD'.le
      _ = _ := by change _ = (ceilDiv w (6 * n) : ℝ) / (D : ℝ) * (6 * (n : ℝ)); ring

end Tilt

end BFAbsolute.Cert
