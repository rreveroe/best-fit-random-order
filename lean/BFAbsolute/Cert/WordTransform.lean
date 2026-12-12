import BFAbsolute.Cert.Rounding
import BFAbsolute.Tail.Bits
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Cert

open BFAbsolute.Tail

section
variable {A S : Type*} [Fintype A]

/-- Product weight of a particular iid word, with no dependence on the automaton state. -/
noncomputable def wordWeight (count : A → ℕ) (n : ℕ) : (len : ℕ) → (Fin len → A) → ℝ
  | 0, _ => 1
  | len + 1, w => ((count (w 0) : ℝ) / n) * wordWeight count n len (Fin.tail w)

omit [Fintype A] in
theorem wordWeight_nonneg (count : A → ℕ) (n len : ℕ) (w : Fin len → A) :
    0 ≤ wordWeight count n len w := by
  induction len with
  | zero => exact zero_le_one
  | succ len ih =>
    change 0 ≤ ((count (w 0) : ℝ) / n) * wordWeight count n len (Fin.tail w)
    exact mul_nonneg (by positivity) (ih (Fin.tail w))

/-- The product weights sum to one for a normalized letter law. -/
theorem wordWeight_sum_one (count : A → ℕ) (n : ℕ) (hn : 0 < n) (hc : ∑ a, count a = n)
    (len : ℕ) : ∑ w : Fin len → A, wordWeight count n len w = 1 := by
  classical
  induction len with
  | zero => simp [wordWeight]
  | succ len ih =>
    let e := (Fin.consEquiv (fun _ : Fin (len + 1) => A)).symm
    calc
      _ = ∑ p : A × (Fin len → A), ((count p.1 : ℝ) / n) * wordWeight count n len p.2 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ a : A, (count a : ℝ) / n := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        change (∑ w : Fin len → A, ((count a : ℝ) / n) * wordWeight count n len w) = _
        rw [← Finset.mul_sum, ih, mul_one]
      _ = 1 := by
        have h : (∑ a : A, (count a : ℝ)) = (n : ℝ) := by exact_mod_cast hc
        rw [show (∑ a : A, (count a : ℝ) / n) = (∑ a : A, (count a : ℝ)) / n by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]]
        rw [h, div_self (by exact_mod_cast hn.ne')]

def hitCount (step : S → A → S × Bool) : (len : ℕ) → (Fin len → A) → S → ℕ
  | 0, _, _ => 0
  | len + 1, w, s => (step s (w 0)).2.toNat + hitCount step len (Fin.tail w) (step s (w 0)).1

private theorem coeff_eq (c n : ℕ) (b : Bool) :
    ((c * hitNumerator b : ℕ) : ℝ) / (6 * (n : ℝ)) = ((c : ℝ) / n) * (5 / 6 : ℝ) ^ b.toNat := by
  cases b <;> simp [hitNumerator, Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The exact transform is the product-law average of the tilt to the observed
hit count. The theorem is valid for every finite population / transition table. -/
theorem transform_eq_word_sum (count : A → ℕ) (n : ℕ) (step : S → A → S × Bool) (s : S) (len : ℕ) :
    transform count n step len s = ∑ w : Fin len → A,
      wordWeight count n len w * (5 / 6 : ℝ) ^ hitCount step len w s := by
  classical
  induction len generalizing s with
  | zero => simp [transform, wordWeight, hitCount]
  | succ len ih =>
    let e := (Fin.consEquiv (fun _ : Fin (len + 1) => A)).symm
    have hs : (∑ w : Fin (len + 1) → A,
        wordWeight count n (len + 1) w * (5 / 6 : ℝ) ^ hitCount step (len + 1) w s) =
          ∑ p : A × (Fin len → A),
            (((count p.1 : ℝ) / n) * (5 / 6 : ℝ) ^ (step s p.1).2.toNat) *
            (wordWeight count n len p.2 * (5 / 6 : ℝ) ^ hitCount step len p.2 (step s p.1).1) := by
      apply Fintype.sum_equiv e
      intro w
      simp only [e, Fin.consEquiv_symm_apply, wordWeight, hitCount, pow_add]
      ring
    rw [hs, Fintype.sum_prod_type]
    calc
      transform count n step (len + 1) s = ∑ a : A,
          (((count a : ℝ) / n) * (5 / 6 : ℝ) ^ (step s a).2.toNat) *
            transform count n step len (step s a).1 := by
        rw [transform]
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = (((count a * hitNumerator (step s a).2 : ℕ) : ℝ) / (6 * (n : ℝ))) *
              transform count n step len (step s a).1 := by ring
          _ = _ := by
            rw [coeff_eq]
            simp only [div_eq_mul_inv]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        change _ = ∑ w : Fin len → A, (((count a : ℝ) / n) * (5 / 6 : ℝ) ^ (step s a).2.toNat) *
          (wordWeight count n len w * (5 / 6 : ℝ) ^ hitCount step len w (step s a).1)
        rw [← Finset.mul_sum, ih]

/-- The exact word-law value is bounded by the directed integer recurrence. -/
theorem word_transform_le_rounded (count : A → ℕ) (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
    (step : S → A → S × Bool) (s : S) (len : ℕ) :
    (∑ w : Fin len → A, wordWeight count n len w * (5 / 6 : ℝ) ^ hitCount step len w s) ≤
      (transformUp count n D step len s : ℝ) / D := by
  rw [← transform_eq_word_sum]
  exact transform_le_transformUp count n D hn hD step len s

end

/-- The six roles enumerated in exactly the order of the certified weight vector. -/
def roleEquiv : Fin 6 ≃ Role where
  toFun j := match j.val with
    | 0 => .narrowMin
    | 1 => .otherMin
    | 2 => .broadMiddle
    | 3 => .starter
    | 4 => .mate
    | _ => .neutral
  invFun := fun
    | .narrowMin => 0
    | .otherMin => 1
    | .broadMiddle => 2
    | .starter => 3
    | .mate => 4
    | .neutral => 5
  left_inv := by intro j; fin_cases j <;> decide
  right_inv := by intro j; cases j <;> decide

def tableStep (z : Regime) (s : WaitingBits) (i : Fin 6) : WaitingBits × Bool :=
  s.step (roleBits z (roleEquiv i))

theorem table_hits_eq_scan (z : Regime) (c : ℕ → Fin 6) (j len : ℕ) (s : WaitingBits) :
    hitCount (tableStep z) len (fun i : Fin len => c (j + i.val)) s =
      scanBits (fun i => roleBits z (roleEquiv (c i))) j len s := by
  induction len generalizing j s with
  | zero => rfl
  | succ len ih =>
    let p := tableStep z s (c j)
    have ht : Fin.tail (fun i : Fin (len + 1) => c (j + i.val)) =
        fun i : Fin len => c (j + 1 + i.val) := by
      funext i
      change c (j + i.succ.val) = c (j + 1 + i.val)
      exact congrArg c (by simp only [Fin.val_succ]; omega)
    rw [hitCount, ht]
    simp only [Fin.val_zero, Nat.add_zero, scanBits]
    change p.2.toNat + hitCount (tableStep z) len (fun i : Fin len => c (j + 1 + i.val)) p.1 =
      scanBits (fun i => roleBits z (roleEquiv (c i))) (j + 1) len p.1 + p.2.toNat
    rw [ih, Nat.add_comm]

/-- The bit count for a word of numbered roles is the actual interval optimum
for the corresponding conservative flags. -/
theorem table_hits_eq_optimal (z : Regime) (c : ℕ → Fin 6) (len : ℕ) :
    hitCount (tableStep z) len (fun i : Fin len => c i.val) WaitingBits.empty =
      earliestScore (waitingEligible (fun i => roleFlags z (roleEquiv (c i)))) len 0 len := by
  have h := table_hits_eq_scan z c 0 len WaitingBits.empty
  simp only [Nat.zero_add] at h
  rw [h]
  simpa using bit_score_eq_optimal z (fun i => roleEquiv (c i)) 0 len

end BFAbsolute.Cert
