import BFAsymptotic.WeakOrderDegree
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace BFAsymptotic.ExactNode
open Finset

/-- Signed deterministic cutoff recursion. The boundary is assigned at
zero budget or at a hit; it is charged once, not once per padded suffix. -/
noncomputable def score {A X : Type*} (next : X → A → X) (cut : X → Prop)
    (pay : X → A → ℚ) (boundary : X → ℚ) : (n : ℕ) → X → (Fin n → A) → ℚ
  | 0, s, _ => boundary s
  | n+1, s, w => @ite _ (cut s) (Classical.propDecidable _) (boundary s)
      (pay s (w 0)+score next cut pay boundary n (next s (w 0)) (Fin.tail w))

def mean {A : Type*} [Fintype A] (p : A → ℚ) (n : ℕ) (f : (Fin n → A) → ℚ) : ℚ :=
  ∑ w, (∏ i, p (w i))*f w

private theorem mean_one {A : Type*} [Fintype A] (p : A → ℚ) (hp : ∑ a, p a = 1)
    (n : ℕ) : (∑ w : Fin n → A, ∏ i, p (w i)) = 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp (fun w => ∏ i, p (w i)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ, ← mul_sum, ih, mul_one,hp]

private theorem mean_const {A : Type*} [Fintype A] (p : A → ℚ) (hp : ∑ a, p a = 1)
    (n : ℕ) (r : ℚ) : mean p n (fun _ => r) = r := by
  unfold mean
  rw [← sum_mul,mean_one p hp,one_mul]

theorem mean_cons {A : Type*} [Fintype A] (p : A → ℚ) (hp : ∑ a, p a = 1)
    (n : ℕ) (F : (Fin (n+1) → A) → ℚ) (f : A → (Fin n → A) → ℚ) (r : A → ℚ)
    (hF : ∀ a w, F (Fin.cons a w) = r a+f a w) :
    mean p (n+1) F = ∑ a, p a*(r a+mean p n (f a)) := by
  classical
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp (fun w => (∏ i, p (w i))*F w), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have he (w : Fin n → A) : F (Fin.consEquiv (fun _ : Fin (n+1) => A) (a,w)) = r a+f a w := hF a w
  simp only [he,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  simp_rw [mul_add]
  rw [sum_add_distrib,← sum_mul,mean_one p hp,one_mul,mul_add]

/-- An exact backward recurrence on indexed states gives the finite-word
mean. Coverage, terminal test and the local arithmetic are explicit
obligations; archived numerical values alone do not instantiate them. -/
theorem recurrence_sound {A X J : Type*} [Fintype A]
    (p : A → ℚ) (hp : ∑ a, p a = 1)
    (next : X → A → X) (cut : X → Prop) (pay : X → A → ℚ) (boundary : X → ℚ)
    (decode : J → X) (step : J → A → J) (v : ℕ → J → ℚ) (H : ℕ)
    (covered : J → Prop)
    (hstep : ∀ j, covered j → ¬cut (decode j) → ∀ a, covered (step j a) ∧ decode (step j a) = next (decode j) a)
    (hzero : ∀ j, covered j → v 0 j = boundary (decode j))
    (hterminal : ∀ h ≤ H, ∀ j, covered j → cut (decode j) → v h j = boundary (decode j))
    (hactive : ∀ h < H, ∀ j, covered j → ¬cut (decode j) →
      v (h+1) j = ∑ a, p a*(pay (decode j) a + v h (step j a))) :
    ∀ n ≤ H, ∀ j, covered j → v n j = mean p n (score next cut pay boundary n (decode j)) := by
  intro n
  induction n with
  | zero => intro _ j hj; rw [hzero j hj]; exact (mean_const p hp 0 _).symm
  | succ n ih =>
    intro hn j hj
    by_cases hc : cut (decode j)
    · rw [hterminal _ hn _ hj hc]
      simpa only [score,if_pos hc] using (mean_const p hp (n+1) (boundary (decode j))).symm
    · rw [hactive n (Nat.lt_of_succ_le hn) j hj hc,
        mean_cons p hp n _ (fun a => score next cut pay boundary n (next (decode j) a)) (pay (decode j))
          (fun a w => by simp only [score,if_neg hc,Fin.cons_zero,Fin.tail_cons])]
      apply sum_congr rfl
      intro a _
      obtain ⟨hs,he⟩ := hstep j hj hc a
      rw [ih (n.le_succ.trans hn) (step j a) hs,he]

end BFAsymptotic.ExactNode
