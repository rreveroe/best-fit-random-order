import BFShared
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BFAbsolute.Prefix

open scoped BigOperators

/-- If an increasing mean has the stated second-moment drift inequality, it
cannot cross the negative-drift bound even at a single finite time. -/
theorem reflected_drift_bound (m v : ℕ → ℝ) (μ σ : ℝ) (hμ : μ < 0)
    (hm : Monotone m) (hv : ∀ i, 0 ≤ v i)
    (hstep : ∀ i, v (i + 1) ≤ v i + 2 * μ * m i + σ) (i : ℕ) :
    m i ≤ σ / (-2 * μ) := by
  by_contra! hbad
  let ε := -(2 * μ * m i + σ)
  have hε : 0 < ε := by
    have h := (div_lt_iff₀ (by linarith : 0 < -2 * μ)).mp hbad
    linarith
  have hdec (t : ℕ) : v (i + t) ≤ v i - (t : ℝ) * ε := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hm' := hm (Nat.le_add_right i t)
      have hmul := mul_le_mul_of_nonpos_left hm' (show 2 * μ ≤ 0 by linarith)
      have hs := hstep (i + t)
      rw [Nat.cast_succ, ← Nat.add_assoc]
      dsimp only [ε]
      linarith only [ih, hmul, hs]
  obtain ⟨t, ht⟩ := exists_nat_gt (v i / ε)
  have hlt := (div_lt_iff₀ hε).mp ht
  linarith only [hdec t, hlt, hv (i + t)]

section IID

variable {A : Type*} [Fintype A] [Nonempty A]

/-- A finite-coordinate word, sampled by the uniform law on all functions
from slots to population labels. Repeated labels are allowed in this iid model. -/
noncomputable def iidPeak (x : A → ℝ) : (n : ℕ) → (Fin n → A) → ℝ
  | 0, _ => 0
  | n + 1, w => max (x (w 0) + iidPeak x n (Fin.tail w)) 0

omit [Fintype A] [Nonempty A] in
private theorem peak_le_succ (x : A → ℝ) (n : ℕ) (w : Fin (n + 1) → A) :
    iidPeak x n (Fin.init w) ≤ iidPeak x (n + 1) w := by
  induction n with
  | zero => exact le_max_right _ _
  | succ n ih =>
    simp only [iidPeak]
    have hzero : Fin.init w 0 = w 0 := rfl
    have htail : Fin.tail (Fin.init w) = Fin.init (Fin.tail w) := by funext i; rfl
    rw [hzero, htail]
    exact max_le_max (add_le_add_left (ih (Fin.tail w)) _) le_rfl

noncomputable def iidMean (x : A → ℝ) (n : ℕ) : ℝ := by
  classical
  exact 𝔼 w : Fin n → A, iidPeak x n w

noncomputable def iidSecond (x : A → ℝ) (n : ℕ) : ℝ := by
  classical
  exact 𝔼 w : Fin n → A, (iidPeak x n w) ^ 2

omit [Nonempty A] in
private theorem wordMean_head (n : ℕ) (G : A → (Fin n → A) → ℝ) :
    (𝔼 w : Fin (n + 1) → A, G (w 0) (Fin.tail w)) = 𝔼 a : A, 𝔼 w : Fin n → A, G a w := by
  classical
  let e := (Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm
  calc
    _ = (𝔼 p : A × (Fin n → A), G p.1 p.2) := Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.expect_product', Finset.univ_product_univ]

private theorem wordMean_init (n : ℕ) (G : (Fin n → A) → ℝ) :
    (𝔼 w : Fin (n + 1) → A, G (Fin.init w)) = 𝔼 w : Fin n → A, G w := by
  classical
  let e := (Fin.snocEquiv (fun _ : Fin (n + 1) => A)).symm
  calc
    _ = (𝔼 p : A × (Fin n → A), G p.2) := Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      have h := Finset.expect_product (Finset.univ : Finset A) (Finset.univ : Finset (Fin n → A))
        (fun p => G p.2)
      rw [Finset.univ_product_univ] at h
      have hconst : (𝔼 _a : A, (𝔼 w : Fin n → A, G w)) = (𝔼 w : Fin n → A, G w) :=
        Fintype.expect_const _
      exact h.trans hconst

theorem iidMean_mono (x : A → ℝ) : Monotone (iidMean x) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold iidMean
  rw [← wordMean_init n (iidPeak x n)]
  exact Finset.expect_le_expect (fun w _ => peak_le_succ x n w)

set_option maxHeartbeats 800000 in
private theorem iidSecond_step (x : A → ℝ) (n : ℕ) : iidSecond x (n + 1) ≤
    iidSecond x n + 2 * (𝔼 a : A, x a) * iidMean x n + (𝔼 a : A, x a ^ 2) := by
  classical
  have hsq (t : ℝ) : max t 0 ^ 2 ≤ t ^ 2 := by
    rcases le_total t 0 with h | h
    · simpa [max_eq_right h] using sq_nonneg t
    · rw [max_eq_left h]
  unfold iidSecond iidMean
  calc
    (𝔼 w : Fin (n + 1) → A, (iidPeak x (n + 1) w) ^ 2) ≤
      𝔼 w : Fin (n + 1) → A, (x (w 0) + iidPeak x n (Fin.tail w)) ^ 2 :=
      Finset.expect_le_expect fun w _ => hsq (x (w 0) + iidPeak x n (Fin.tail w))
    _ = 𝔼 a : A, 𝔼 w : Fin n → A, (x a + iidPeak x n w) ^ 2 :=
      wordMean_head n (fun a w => (x a + iidPeak x n w) ^ 2)
    _ = _ := by
      have he (a : A) : (𝔼 w : Fin n → A, (x a + iidPeak x n w) ^ 2) =
          (𝔼 w : Fin n → A, iidPeak x n w ^ 2) + (2 * x a) * (𝔼 w : Fin n → A, iidPeak x n w) + x a ^ 2 := by
        have hr : (fun w : Fin n → A => (x a + iidPeak x n w) ^ 2) =
            fun w => iidPeak x n w ^ 2 + (2 * x a) * iidPeak x n w + x a ^ 2 := by
          funext w; ring
        have hc : (𝔼 _w : Fin n → A, x a ^ 2) = x a ^ 2 := Fintype.expect_const _
        rw [hr, Finset.expect_add_distrib, Finset.expect_add_distrib,
          ← Finset.mul_expect Finset.univ (iidPeak x n) (2 * x a), hc]
      let M := (𝔼 w : Fin n → A, iidPeak x n w)
      let V := (𝔼 w : Fin n → A, iidPeak x n w ^ 2)
      have hf : (𝔼 a : A, 𝔼 w : Fin n → A, (x a + iidPeak x n w) ^ 2) =
          𝔼 a : A, (V + (2 * x a) * M + x a ^ 2) :=
        Finset.expect_congr rfl fun a _ => he a
      have hv : (𝔼 _a : A, V) = V := Fintype.expect_const _
      change _ = V + 2 * (𝔼 a : A, x a) * M + (𝔼 a : A, x a ^ 2)
      rw [hf, Finset.expect_add_distrib, Finset.expect_add_distrib, hv,
        ← Finset.expect_mul Finset.univ (fun a : A => 2 * x a) M,
        ← Finset.mul_expect Finset.univ x 2]

/-- ABS-IID-REFLECT. Uniform iid draws from the empirical population have a
finite-horizon mean peak bounded by second moment divided by negative twice the drift.
The comparison with a permutation without replacement is a separate lemma. -/
theorem iid_peak_le_drift (x : A → ℝ) (hμ : (𝔼 a : A, x a) < 0) (n : ℕ) :
    iidMean x n ≤ (𝔼 a : A, x a ^ 2) / (-2 * (𝔼 a : A, x a)) := by
  exact reflected_drift_bound (iidMean x) (iidSecond x) _ _ hμ (iidMean_mono x)
    (fun n => Finset.expect_nonneg fun w _ => sq_nonneg (iidPeak x n w)) (iidSecond_step x) n

end IID

end BFAbsolute.Prefix
