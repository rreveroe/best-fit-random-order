import BFAsymptotic.TemplateDeviation

namespace BFAsymptotic
open WarmSampling CycleLaw

noncomputable section
variable {B : Type*} [Fintype B]

private theorem avg_sub (p : CycleLaw B) (f g : B → ℝ) :
    p.average (fun x => f x-g x) = p.average f-p.average g := by
  simp only [CycleLaw.average,tsum_fintype,mul_sub,Finset.sum_sub_distrib]

private theorem iid_cons_finite_mean (p : CycleLaw B) (n : ℕ) (f : (Fin (n+1) → B) → ℝ) :
    (p.iid (n+1)).average f = p.average (fun b => (p.iid n).average (fun w => f (Fin.cons b w))) :=
  iid_average_succ p n f (∑ w, |f w|) (fun w => Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (Finset.mem_univ w))

private theorem iid_centered_sum_mean (p : CycleLaw B) (f : B → ℝ) (hf : p.average f = 0) (n : ℕ) :
    (p.iid n).average (fun w => ∑ j, f (w j)) = 0 := by
  induction n with
  | zero => simp [CycleLaw.average_const]
  | succ n ih =>
    rw [iid_cons_finite_mean]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,finite_avg_add,average_const,ih,add_zero,hf]

private theorem iid_centered_sum_square (p : CycleLaw B) (f : B → ℝ) (hf : p.average f = 0) (n : ℕ) :
    (p.iid n).average (fun w => (∑ j, f (w j))^2) = (n:ℝ)*p.average (fun b => f b^2) := by
  induction n with
  | zero => simp [CycleLaw.average_const]
  | succ n ih =>
    rw [iid_cons_finite_mean]
    have he (a : B) (w : Fin n → B) : (∑ j : Fin (n+1), f (Fin.cons (α := fun _ => B) a w j))^2 =
        (∑ j, f (w j))^2+2*f a*(∑ j, f (w j))+f a^2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    simp only [he,finite_avg_add,finite_avg_scale,average_const,iid_centered_sum_mean p f hf n,mul_zero,add_zero,ih,Nat.cast_succ,add_mul,one_mul]

private theorem centered_sq_le_raw_sq (p : CycleLaw B) (f : B → ℝ) :
    p.average (fun b => (f b-p.average f)^2) ≤ p.average (fun b => f b^2) := by
  have he (b : B) : (f b-p.average f)^2 = f b^2+(p.average f)^2-2*p.average f*f b := by ring
  simp only [he,avg_sub,finite_avg_add,finite_avg_scale,average_const]
  nlinarith only [sq_nonneg (p.average f)]

/-- U2-TEMPLATE-VARIANCE: independent draws of entire templates, each
with at most three slots. The total centered variance over all rounded
classes is at most 9 times the number of independent template draws. -/
theorem iid_template_variance_sum {A : Type*} [Fintype A] (p : CycleLaw B) (slots : B → A → ℕ)
    (hs : ∀ b, ∑ i, slots b i ≤ 3) (n : ℕ) :
    (∑ i : A, (p.iid n).average (fun w =>
      ((∑ j, (slots (w j) i:ℝ))-(n:ℝ)*p.average (fun b => (slots b i:ℝ)))^2)) ≤ 9*(n:ℝ) := by
  let f (i : A) (b : B) := (slots b i:ℝ)
  let z (i : A) (b : B) := f i b-p.average (f i)
  have h0 (i : A) : p.average (z i) = 0 := by simp only [z,avg_sub,average_const,sub_self]
  have hc (i : A) (w : Fin n → B) :
      (∑ j, f i (w j))-(n:ℝ)*p.average (f i) = ∑ j, z i (w j) := by
    simp only [z,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ i : A, (p.iid n).average (fun w => ((∑ j, f i (w j))-(n:ℝ)*p.average (f i))^2)) ≤ _
  simp only [hc,iid_centered_sum_square p (z _) (h0 _) n,← Finset.mul_sum]
  have hV : (∑ i : A, p.average (fun b => z i b^2)) ≤ 9 := by
    calc
      _ ≤ ∑ i, p.average (fun b => f i b^2) := Finset.sum_le_sum (fun i _ => centered_sq_le_raw_sq p (f i))
      _ = p.average (fun b => ∑ i, f i b^2) := (finite_avg_sum p Finset.univ (fun i b => f i b^2)).symm
      _ ≤ _ := by
        rw [← p.average_const 9]
        apply finite_avg_mono
        intro b
        dsimp [f]
        exact_mod_cast template_histogram_sq_le_nine Finset.univ (slots b) (hs b)
  exact (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg n)).trans_eq (mul_comm _ _)

end
end BFAsymptotic
