import BFAsymptotic.CycleProduct

namespace BFAsymptotic.PredictableTrials
open CycleLaw

variable {A H : Type*}

/-- Record a coordinate only when the selector requests it *before* the
coordinate is revealed. Unrecorded letters still update the history.
After the calendar expires, fill the remaining output slots with fresh
padding. A kept letter discards one unused padding coordinate. -/
def observe (takeBefore : H → Bool) (advance : H → A → H) (h : H) :
    (n k : ℕ) → (Fin n → A) → (Fin k → A) → (Fin k → A)
  | 0, _, _, pad => pad
  | _+1, 0, _, pad => pad
  | n+1, k+1, word, pad =>
    let x := word 0
    let h' := advance h x
    if takeBefore h then
      Fin.cons x (observe takeBefore advance h' n k (Fin.tail word) (Fin.tail pad))
    else observe takeBefore advance h' n (k+1) (Fin.tail word) pad
termination_by n _ _ _ => n

private theorem average_abs_bound (p : CycleLaw A) (f : A → ℝ) (M : ℝ)
    (hf : ∀ a, |f a| ≤ M) : |p.average f| ≤ M := by
  apply abs_le.mpr
  have hs := p.summable_bdd f M hf
  constructor
  · have h := p.average_le (fun x => (abs_le.mp (hf x)).1) (p.summable.mul_right (-M)) hs
    simpa only [p.average_const] using h
  · have h := p.average_le (fun x => (abs_le.mp (hf x)).2) hs (p.summable.mul_right M)
    simpa only [p.average_const] using h

private theorem iid_tail_average (p : CycleLaw A) (n : ℕ) (f : (Fin n → A) → ℝ)
    (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    (p.iid (n+1)).average (fun z => f (Fin.tail z)) = (p.iid n).average f := by
  rw [iid_average_succ p n (fun z => f (Fin.tail z)) M (fun z => hf _)]
  simp only [Fin.tail_cons, CycleLaw.average_const]

/-- The padded first-trial array has exactly the product law for every
initial history, finite calendar and predictable selector. No assertion
is made conditional on completion of a trial pair or success of a match. -/
theorem average_observe (p : CycleLaw A) (takeBefore : H → Bool) (advance : H → A → H)
    (h : H) (n k : ℕ) (f : (Fin k → A) → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    (p.iid n).average (fun w => (p.iid k).average (fun pad => f (observe takeBefore advance h n k w pad))) =
      (p.iid k).average f := by
  induction n generalizing h k with
  | zero => simp [observe,CycleLaw.average_const]
  | succ n ih =>
    cases k with
    | zero => simp [observe,CycleLaw.average_const]
    | succ k =>
      rw [iid_average_succ p n _ M (fun w => average_abs_bound _ _ M (fun pad => hf _))]
      cases ht : takeBefore h with
      | false =>
        have h₀ (x : A) :
            (p.iid n).average (fun w => (p.iid (k+1)).average (fun pad =>
              f (observe takeBefore advance h (n+1) (k+1) (Fin.cons x w) pad))) =
              (p.iid (k+1)).average f := by
          simpa only [observe,Fin.cons_zero,Fin.tail_cons,ht,Bool.false_eq_true,if_false] using
            ih (advance h x) (k+1) f hf
        simp only [h₀, CycleLaw.average_const]
      | true =>
        have h₁ (x : A) :
            (p.iid n).average (fun w => (p.iid (k+1)).average (fun pad =>
              f (observe takeBefore advance h (n+1) (k+1) (Fin.cons x w) pad))) =
              (p.iid k).average (fun z => f (Fin.cons x z)) := by
          have hpad (w : Fin n → A) : (p.iid (k+1)).average (fun pad =>
              f (observe takeBefore advance h (n+1) (k+1) (Fin.cons x w) pad)) =
              (p.iid k).average (fun pad => f (Fin.cons x (observe takeBefore advance (advance h x) n k w pad))) := by
            simp only [observe,Fin.cons_zero,Fin.tail_cons,ht,if_true]
            exact iid_tail_average p k
              (fun z => f (Fin.cons x (observe takeBefore advance (advance h x) n k w z))) M
              (fun z => hf (Fin.cons x (observe takeBefore advance (advance h x) n k w z)))
          simp only [hpad]
          exact ih (advance h x) k _ (fun z => hf _)
        simp only [h₁]
        exact (iid_average_succ p k f M hf).symm

end BFAsymptotic.PredictableTrials
