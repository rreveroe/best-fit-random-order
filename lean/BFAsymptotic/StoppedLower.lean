import BFAsymptotic.StoppedInventory

namespace BFAsymptotic
open CycleLaw

/-- Add rewards only before the first stop. The boundary value is charged
once, including on paths still active at the deterministic horizon. -/
noncomputable def stoppedNet {A X : Type*} (step : X → A → X) (go early : X → Prop)
    (r : X → A → ℝ) (L : X → ℝ) : (n : ℕ) → X → (Fin n → A) → ℝ
  | 0, s, _ => L s
  | n+1, s, w => @ite ℝ (go s ∧ ¬early s) (Classical.propDecidable _)
    (r s (w 0) + stoppedNet step go early r L n (step s (w 0)) (Fin.tail w)) (L s)

lemma iid_average_cons_add {A : Type*} [Fintype A] (p : CycleLaw A) (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ) (r : A → ℝ) (g : A → (Fin n → A) → ℝ)
    (he : ∀ a w, f (Fin.cons a w) = r a+g a w) :
    (p.iid (n+1)).average f = p.average (fun a => r a+(p.iid n).average (g a)) := by
  classical
  rw [iid_average_succ p n f (∑ w, |f w|) (fun w => Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ w))]
  simp only [he]
  congr 1
  funext a
  unfold average
  simp_rw [mul_add]
  rw [Summable.tsum_add Summable.of_finite Summable.of_finite,tsum_mul_right,(p.iid n).total,one_mul]

/-- A locally feasible lower potential bounds the signed payoff with the
final potential still present, from any current nonterminal state. -/
theorem stopped_lower {A X : Type*} [Fintype A] (p : CycleLaw A) (step : X → A → X) (go : X → Prop)
    (r : X → A → ℝ) (L : X → ℝ)
    (hl : ∀ s, go s → L s ≤ p.average (fun a => r s a+L (step s a)))
    (n : ℕ) (s : X) :
    L s ≤ (p.iid n).average (stoppedNet step go (fun _ => False) r L n s) := by
  induction n generalizing s with
  | zero => simp [stoppedNet,average_const]
  | succ n ih =>
    by_cases hs : go s
    · rw [iid_average_cons_add _ n _ (r s) (fun a => stoppedNet step go (fun _ => False) r L n (step s a))
        (fun a w => by simp [stoppedNet, hs])]
      exact (hl s hs).trans (p.average_le (fun a => add_le_add_left (ih (step s a)) _) Summable.of_finite Summable.of_finite)
    · simp [stoppedNet,hs,average_const]

/-- An adapted early cutoff gives a lower bound for the uncensored
signed payoff (with potential), for every additional finite horizon. -/
theorem stopped_lower_censor {A X : Type*} [Fintype A] (p : CycleLaw A) (step : X → A → X) (go early : X → Prop)
    (r : X → A → ℝ) (L : X → ℝ)
    (hl : ∀ s, go s → L s ≤ p.average (fun a => r s a+L (step s a)))
    (n k : ℕ) (s : X) :
    (p.iid n).average (stoppedNet step go early r L n s) ≤
      (p.iid (k+n)).average (stoppedNet step go (fun _ => False) r L (k+n) s) := by
  induction n generalizing s with
  | zero => simpa only [stoppedNet,average_const,Nat.add_zero] using stopped_lower p step go r L hl k s
  | succ n ih =>
    by_cases hs : go s ∧ ¬early s
    · rw [show k+(n+1) = (k+n)+1 by omega,
        iid_average_cons_add _ n _ (r s) (fun a => stoppedNet step go early r L n (step s a))
          (fun a w => by simp only [stoppedNet,if_pos hs,Fin.cons_zero,Fin.tail_cons]),
        iid_average_cons_add _ (k+n) _ (r s) (fun a => stoppedNet step go (fun _ => False) r L (k+n) (step s a))
          (fun a w => by simp [stoppedNet,hs.1])]
      exact p.average_le (fun a => add_le_add_left (ih (step s a)) _) Summable.of_finite Summable.of_finite
    · simp only [stoppedNet,if_neg hs,average_const]
      exact stopped_lower p step go r L hl (k+(n+1)) s

/-- Identify the finite score with the real observation at the chosen
endpoint, when incremental rewards are differences of an observable. -/
theorem stoppedNet_trace {A X : Type*} (step : X → A → X) (go early : X → Prop)
    (G L : X → ℝ) (c : ℝ) (n : ℕ) (s : X) (w : Fin n → A) :
    let k := truncatedExit step (fun s => go s ∧ ¬early s) n s w
    let t := ((List.ofFn w).take k).foldl step s
    stoppedNet step go early (fun s a => G (step s a)-G s-c) L n s w = G t-G s-c*k+L t := by
  induction n generalizing s with
  | zero => simp [truncatedExit, stoppedNet]
  | succ n ih =>
    by_cases hs : go s ∧ ¬early s
    · simp only [stoppedNet,truncatedExit,if_pos hs,List.ofFn_succ,Nat.add_comm 1,List.take_succ_cons,List.foldl_cons]
      rw [ih]
      change _ = G (((List.ofFn (Fin.tail w)).take _).foldl step (step s (w 0))) - _ - _ +
        L (((List.ofFn (Fin.tail w)).take _).foldl step (step s (w 0)))
      push_cast
      ring
    · simp [stoppedNet,truncatedExit,hs]

end BFAsymptotic
