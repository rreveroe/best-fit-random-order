import BFAsymptotic.TemplateIIDVariance
import BFAsymptotic.WarmPopulationMax

namespace BFAsymptotic
open WarmSampling CycleLaw
open scoped Classical

noncomputable section

/-- Work with exactly the existing finite uniform law, also for pairs
of independent finite experiments. -/
theorem uniform_average_mean {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (uniformLaw A).average f = mean f := by
  simp only [CycleLaw.average,uniformLaw,tsum_fintype,mean,div_eq_mul_inv,← Finset.sum_mul,mul_comm,mul_one]

theorem uniform_product_average {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → ℝ) :
    (uniformLaw (A × B)).average f = (uniformLaw A).average (fun a => (uniformLaw B).average (fun b => f (a,b))) := by
  simp_rw [uniform_average_mean]
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Exact mean of the total content of b independent copies of one
finite slot stock. -/
theorem iid_sum_average {A : Type*} [Fintype A] (p : CycleLaw A) (f : A → ℝ) (b : ℕ) :
    (p.iid b).average (fun w => ∑ j, f (w j)) = (b:ℝ)*p.average f := by
  induction b with
  | zero => simp [CycleLaw.average_const]
  | succ b ih =>
    let F (w : Fin (b+1) → A) := ∑ j, f (w j)
    have h : ∀ w, |F w| ≤ ∑ a, |F a| := fun w =>
      Finset.single_le_sum (fun x _ => abs_nonneg (F x)) (Finset.mem_univ w)
    change (p.iid (b+1)).average F = _
    rw [iid_average_succ p b F _ h]
    simp only [F,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,finite_avg_add,CycleLaw.average_const,ih,Nat.cast_succ,add_mul,one_mul]
    ring

end
end BFAsymptotic
