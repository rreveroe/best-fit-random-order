import BFAsymptotic.CycleProduct
import BFAsymptotic.RenewalSlice
import Mathlib.Tactic.NormNum

namespace BFAsymptotic
open CycleLaw

/-- Sum over the first `k` complete cycle rewards in the word. -/
noncomputable def cyclePrefix {A : Type*} {n : ℕ} (z : A → ℝ) (w : Fin n → A) (k : ℕ) : ℝ :=
  ((List.ofFn w).take k |>.map z).sum

def cycleCrosses {A : Type*} {n : ℕ} (z : A → ℝ) (w : Fin n → A) (x y : ℝ) : Prop :=
  ∃ k ≤ n, x < y + cyclePrefix z w k

private theorem cross_cons {A : Type*} {n : ℕ} (z : A → ℝ) (a : A) (w : Fin n → A)
    (x y : ℝ) : cycleCrosses z (Fin.cons a w) x y ↔ x < y ∨ cycleCrosses z w x (y + z a) := by
  have htake (k : ℕ) : cyclePrefix z (Fin.cons a w) (k+1) = z a + cyclePrefix z w k := by
    simp [cyclePrefix, List.ofFn_succ, List.take_succ_cons]
  constructor
  · rintro ⟨k, hk, hx⟩
    cases k with
    | zero => exact Or.inl (by simpa [cyclePrefix] using hx)
    | succ j =>
      refine Or.inr ⟨j, Nat.le_of_succ_le_succ hk, ?_⟩
      rw [htake] at hx
      simpa only [add_assoc] using hx
  · rintro (hx | ⟨k,hk,hx⟩)
    · exact ⟨0, Nat.zero_le _, by simpa [cyclePrefix] using hx⟩
    · exact ⟨k+1, Nat.succ_le_succ hk, by simpa only [htake, add_assoc] using hx⟩

/-- L4-PREFIX-EXP: one-sided finite-horizon maximal bound for iid cycle
increments. This inducts on the actual product law, not on a fixed-time
Chernoff estimate at a randomly chosen index. -/
theorem iid_prefix_cross_exp {A : Type*} (p : CycleLaw A) (z : A → ℝ) (θ d : ℝ)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d)
    (hs : Summable (fun a => p.weight a * Real.exp (θ*z a)))
    (hm : p.average (fun a => Real.exp (θ*z a)) ≤ Real.exp d)
    (n : ℕ) (x y : ℝ) :
    (p.iid n).mass (fun w => cycleCrosses z w x y) ≤ Real.exp (θ*(y-x) + d*n) := by
  classical
  induction n generalizing y with
  | zero =>
    by_cases hy : x < y
    · apply ((p.iid 0).mass_le_one _).trans
      apply Real.one_le_exp
      exact add_nonneg (mul_nonneg hθ (sub_nonneg.mpr hy.le)) (mul_nonneg hd (Nat.cast_nonneg _))
    · rw [(p.iid 0).mass_false (fun w h => hy (by
        obtain ⟨k,hk,hk'⟩ := h
        have hz : k = 0 := Nat.eq_zero_of_le_zero hk
        simpa [hz, cyclePrefix] using hk'))]
      exact Real.exp_nonneg _
  | succ n ih =>
    by_cases hy : x < y
    · apply ((p.iid (n+1)).mass_le_one _).trans
      apply Real.one_le_exp
      exact add_nonneg (mul_nonneg hθ (sub_nonneg.mpr hy.le)) (mul_nonneg hd (Nat.cast_nonneg _))
    · rw [iid_mass_succ]
      have he (a : A) :
          (p.iid n).mass (fun w => cycleCrosses z (Fin.cons a w) x y) =
            (p.iid n).mass (fun w => cycleCrosses z w x (y+z a)) := by
        congr 1
        funext w
        exact propext ((cross_cons z a w x y).trans (by simp [hy]))
      simp only [he]
      let b := Real.exp (θ*(y-x) + d*n)
      let f (a : A) := (p.iid n).mass (fun w => cycleCrosses z w x (y+z a))
      have hf : Summable (fun a => p.weight a * f a) :=
        p.summable_bdd f 1 (fun a => by
          rw [abs_of_nonneg ((p.iid n).mass_nonneg _)]
          exact (p.iid n).mass_le_one _)
      have hr : Summable (fun a => p.weight a * (b * Real.exp (θ*z a))) := by
        simpa only [mul_left_comm (p.weight _)] using hs.mul_left b
      have hc (a : A) : f a ≤ b * Real.exp (θ*z a) := by
        calc
          _ ≤ Real.exp (θ*(y+z a-x) + d*n) := ih (y+z a)
          _ = _ := by dsimp [b]; rw [← Real.exp_add]; congr 1; ring
      have hval : p.average (fun a => b * Real.exp (θ*z a)) = b * p.average (fun a => Real.exp (θ*z a)) := by
        unfold average
        simp_rw [mul_left_comm (p.weight _), tsum_mul_left]
      calc
        _ = p.average f := rfl
        _ ≤ p.average (fun a => b * Real.exp (θ*z a)) := p.average_le hc hf hr
        _ ≤ Real.exp (θ*(y-x) + d*(n+1 : ℕ)) := by
          rw [hval]
          refine (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans_eq ?_
          dsimp [b]
          rw [← Real.exp_add, Nat.cast_succ]
          congr 1
          ring

private theorem cyclePrefix_neg {A : Type*} {n : ℕ} (z : A → ℝ) (w : Fin n → A) (k : ℕ) :
    cyclePrefix (fun a => -z a) w k = -cyclePrefix z w k := by
  unfold cyclePrefix
  induction (List.ofFn w).take k with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

/-- Two-sided maximal bound for the centered cycle rewards. The two mgf
assumptions are at the two signs of the same tilt. -/
theorem iid_prefix_abs_exp {A : Type*} (p : CycleLaw A) (z : A → ℝ) (θ d : ℝ)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d)
    (hsPos : Summable (fun a => p.weight a * Real.exp (θ*z a)))
    (hsNeg : Summable (fun a => p.weight a * Real.exp ((-θ)*z a)))
    (hmPos : p.average (fun a => Real.exp (θ*z a)) ≤ Real.exp d)
    (hmNeg : p.average (fun a => Real.exp ((-θ)*z a)) ≤ Real.exp d)
    (n : ℕ) (x : ℝ) :
    (p.iid n).mass (fun w => ∃ k ≤ n, x < |cyclePrefix z w k|) ≤
      2 * Real.exp (d*n-θ*x) := by
  have hu := iid_prefix_cross_exp p z θ d hθ hd hsPos hmPos n x 0
  have hv := iid_prefix_cross_exp p (fun a => -z a) θ d hθ hd
    (by simpa only [mul_neg, neg_mul] using hsNeg) (by simpa only [mul_neg, neg_mul] using hmNeg) n x 0
  have hr := (p.iid n).mass_or_le_add (fun w => cycleCrosses z w x 0) (fun w => cycleCrosses (fun a => -z a) w x 0)
  apply le_trans _ (hr.trans ((add_le_add hu hv).trans_eq _))
  · apply (p.iid n).mass_mono
    rintro w ⟨k,hk,hx⟩
    rcases lt_abs.mp hx with h | h
    · exact Or.inl ⟨k,hk,by simpa only [zero_add] using h⟩
    · exact Or.inr ⟨k,hk,by simpa only [zero_add, cyclePrefix_neg] using h⟩
  · have harg : θ*(0-x) + d*n = d*n-θ*x := by ring
    rw [harg]
    ring

end BFAsymptotic
