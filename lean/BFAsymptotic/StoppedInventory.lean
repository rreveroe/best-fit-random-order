import BFAsymptotic.CycleProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BFAsymptotic
open CycleLaw

/-- Truncated exit time in arrival steps, including the step on which the
state first exits. If already outside at the initial time, it is zero. -/
noncomputable def truncatedExit {A X : Type*} (next : X → A → X) (high : X → Prop) :
    (n : ℕ) → X → (Fin n → A) → ℕ
  | 0, _, _ => 0
  | n+1, s, w => @ite ℕ (high s) (Classical.propDecidable _)
      (1+truncatedExit next high n (next s (w 0)) (Fin.tail w)) 0

noncomputable def truncatedScore {A X : Type*} (next : X → A → X) (high : X → Prop)
    (timeFactor : ℝ) (H : X → ℝ) : (n : ℕ) → X → (Fin n → A) → ℝ
  | 0, s, _ => H s
  | n+1, s, w => @ite ℝ (high s) (Classical.propDecidable _)
      (timeFactor*truncatedScore next high timeFactor H n (next s (w 0)) (Fin.tail w)) (H s)

private theorem exit_score_lower {A X : Type*} (next : X → A → X) (high : X → Prop)
    (timeFactor : ℝ) (H : X → ℝ) (ht : 0 ≤ timeFactor) (hH : ∀ s, 1 ≤ H s)
    (n : ℕ) (s : X) (w : Fin n → A) :
    timeFactor^(truncatedExit next high n s w) ≤ truncatedScore next high timeFactor H n s w := by
  induction n generalizing s with
  | zero => simpa [truncatedExit,truncatedScore] using hH s
  | succ n ih =>
    by_cases hs : high s
    · simp only [truncatedExit,truncatedScore,if_pos hs,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_left (ih (next s (w 0)) (Fin.tail w)) ht
    · simpa [truncatedExit,truncatedScore, hs] using hH s

private lemma some_abs_bound {A : Type*} [Fintype A] (f : A → ℝ) : ∃ c, ∀ a, |f a| ≤ c := by
  refine ⟨∑ i, |f i|,fun a => ?_⟩
  exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ _)

/-- Finite-horizon optional stopping, directly by independent product
induction. A one-step inventory inequality suffices only while high. -/
theorem truncated_exit_moment_le {A X : Type*} [Fintype A] (p : CycleLaw A)
    (next : X → A → X) (high : X → Prop) (timeFactor : ℝ) (ht : 0 ≤ timeFactor)
    (H : X → ℝ) (hH : ∀ s, 1 ≤ H s)
    (hlocal : ∀ s, high s → timeFactor*p.average (fun a => H (next s a)) ≤ H s)
    (n : ℕ) (s : X) :
    (p.iid n).average (fun w => timeFactor^(truncatedExit next high n s w)) ≤ H s := by
  classical
  have hscore (n : ℕ) (s : X) : (p.iid n).average (truncatedScore next high timeFactor H n s) ≤ H s := by
    induction n generalizing s with
    | zero => simpa only [truncatedScore,CycleLaw.average_const] using le_rfl (a := H s)
    | succ n ih =>
      by_cases h : high s
      · let f := truncatedScore next high timeFactor H (n+1) s
        obtain ⟨K,hK⟩ := some_abs_bound f
        change (p.iid (n+1)).average f ≤ _
        rw [iid_average_succ p n f K hK]
        have he (x : A) (w : Fin n → A) :
            f (Fin.cons x w) = timeFactor * truncatedScore next high timeFactor H n (next s x) w := by
          simp only [f,truncatedScore, if_pos h, Fin.cons_zero, Fin.tail_cons]
        simp only [he]
        have huv (x : A) :
            (p.iid n).average (fun w => timeFactor*truncatedScore next high timeFactor H n (next s x) w) =
              timeFactor*(p.iid n).average (truncatedScore next high timeFactor H n (next s x)) := by
          unfold average
          simp_rw [mul_left_comm ((p.iid n).weight _),tsum_mul_left]
        simp only [huv]
        have hh := p.average_le (fun x => mul_le_mul_of_nonneg_left (ih (next s x)) ht)
          (Summable.of_finite) (Summable.of_finite)
        apply hh.trans
        have hv : p.average (fun a => timeFactor * H (next s a)) = timeFactor*p.average (fun a => H (next s a)) := by
          unfold average
          simp_rw [mul_left_comm (p.weight _),tsum_mul_left]
        rw [hv]
        exact hlocal s h
      · simp [truncatedScore,h,CycleLaw.average_const]
  have hle (w : Fin n → A) : timeFactor^(truncatedExit next high n s w) ≤ truncatedScore next high timeFactor H n s w :=
    exit_score_lower next high timeFactor H ht hH n s w
  exact (p.iid n).average_le hle Summable.of_finite Summable.of_finite |>.trans (hscore n s)

/-- A truncated expected exit time from constant negative drift. Stopping
preserves the nonnegative residual budget, which can then be dropped. -/
theorem truncated_exit_mean_mul_le {A X : Type*} [Fintype A] (p : CycleLaw A)
    (next : X → A → X) (high : X → Prop) (δ : ℝ)
    (H : X → ℝ) (hH : ∀ s, 0 ≤ H s)
    (hlocal : ∀ s, high s → p.average (fun a => H (next s a)) + δ ≤ H s)
    (n : ℕ) (s : X) :
    δ*(p.iid n).average (fun w => (truncatedExit next high n s w : ℝ)) ≤ H s := by
  classical
  induction n generalizing s with
  | zero => simpa [truncatedExit, CycleLaw.average_const] using hH s
  | succ n ih =>
    let f (w : Fin (n+1) → A) : ℝ := truncatedExit next high (n+1) s w
    by_cases h : high s
    · obtain ⟨K,hK⟩ := some_abs_bound f
      change δ*(p.iid (n+1)).average f ≤ _
      rw [iid_average_succ p n f K hK]
      have hstep (x : A) (w : Fin n → A) :
          f (Fin.cons x w) = 1+(truncatedExit next high n (next s x) w : ℝ) := by
        simp only [f,truncatedExit, if_pos h,Fin.cons_zero,Fin.tail_cons,Nat.cast_add,Nat.cast_one]
      simp only [hstep]
      have hh (a : A) : (p.iid n).average (fun w => 1+(truncatedExit next high n (next s a) w : ℝ)) =
          1+(p.iid n).average (fun w => (truncatedExit next high n (next s a) w : ℝ)) := by
        unfold average
        simp_rw [mul_add,mul_one]
        rw [Summable.tsum_add (p.iid n).summable Summable.of_finite,(p.iid n).total]
      simp only [hh]
      let g (a : A) := (p.iid n).average (fun w => (truncatedExit next high n (next s a) w : ℝ))
      have he : δ*p.average (fun a => 1+g a) = δ+p.average (fun a => δ*g a) := by
        unfold average
        simp_rw [mul_add,mul_one]
        rw [Summable.tsum_add p.summable Summable.of_finite,p.total, mul_add,mul_one]
        simp_rw [mul_left_comm (p.weight _),tsum_mul_left]
      change δ*p.average (fun a => 1+g a) ≤ _
      rw [he]
      have hb := p.average_le (fun a => ih (next s a)) Summable.of_finite Summable.of_finite
      apply (add_le_add_left hb δ).trans
      rw [add_comm]
      exact hlocal s h
    · have he : f = fun _ => 0 := by funext w; simp [f,truncatedExit,h]
      change δ*(p.iid (n+1)).average f ≤ _
      simpa [he,CycleLaw.average_const] using hH s

end BFAsymptotic
