import BFAsymptotic.RenewalMGF
import Mathlib.Algebra.BigOperators.Fin

namespace BFAsymptotic
namespace CycleLaw

/-- Finite product of a discrete law. Its weight is the actual product over
ordered coordinates; the definition makes independence explicit. -/
noncomputable def iid {A : Type*} (p : CycleLaw A) (n : ℕ) : CycleLaw (Fin n → A) := by
  induction n with
  | zero =>
    exact { weight := fun _ => 1
            nonneg := fun _ => zero_le_one
            summable := Summable.of_finite
            total := by simp }
  | succ n prior =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    let f (w : Fin (n+1) → A) : ℝ := p.weight (w 0) * prior.weight (Fin.tail w)
    have hf (a : A) (u : Fin n → A) : f (e (a,u)) = p.weight a * prior.weight u := by
      change p.weight ((@Fin.cons n (fun _ => A) a u) 0) *
        prior.weight (@Fin.tail n (fun _ => A) (@Fin.cons n (fun _ => A) a u)) = _
      rw [Fin.cons_zero, Fin.tail_cons]
    have hs : Summable (fun z : A × (Fin n → A) => f (e z)) := by
      apply (summable_prod_of_nonneg (fun z => by rw [hf]; exact mul_nonneg (p.nonneg _) (prior.nonneg _))).2
      constructor
      · intro z
        simpa only [hf] using prior.summable.mul_left (p.weight z)
      · simp only [hf, tsum_mul_left, prior.total, mul_one]
        exact p.summable
    refine { weight := f
             nonneg := fun _ => mul_nonneg (p.nonneg _) (prior.nonneg _)
             summable := e.summable_iff.mp hs
             total := ?_ }
    rw [← e.tsum_eq f, hs.tsum_prod]
    simp only [hf, tsum_mul_left, prior.total, mul_one, p.total]

@[simp] theorem iid_weight_prod {A : Type*} (p : CycleLaw A) (n : ℕ) (w : Fin n → A) :
    (p.iid n).weight w = ∏ j, p.weight (w j) := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change p.weight (w 0) * (p.iid n).weight (Fin.tail w) = _
    rw [ih]
    rfl

theorem iid_average_succ {A : Type*} (p : CycleLaw A) (n : ℕ) (f : (Fin (n+1) → A) → ℝ)
    (K : ℝ) (h : ∀ w, |f w| ≤ K) :
    (p.iid (n+1)).average f = p.average (fun x => (p.iid n).average (fun w => f (Fin.cons x w))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  have hs : Summable (fun c : A × (Fin n → A) => (p.iid (n+1)).weight (e c) * f (e c)) :=
    e.summable_iff.mpr ((p.iid (n+1)).summable_bdd f K h)
  unfold average
  rw [← e.tsum_eq, hs.tsum_prod]
  apply tsum_congr
  intro x
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  change (p.weight ((@Fin.cons n (fun _ => A) x w) 0) *
    (p.iid n).weight (@Fin.tail n (fun _ => A) (@Fin.cons n (fun _ => A) x w))) * f (Fin.cons x w) = _
  simp only [Fin.cons_zero, Fin.tail_cons, mul_assoc]

noncomputable def indicator {A : Type*} (E : A → Prop) (x : A) : ℝ :=
  @ite ℝ (E x) (Classical.propDecidable _) 1 0

@[simp] lemma indicator_yes {A : Type*} {E : A → Prop} {x : A} (h : E x) : indicator E x = 1 := by
  unfold indicator
  exact if_pos h

@[simp] lemma indicator_no {A : Type*} {E : A → Prop} {x : A} (h : ¬E x) : indicator E x = 0 := by
  unfold indicator
  exact if_neg h

lemma indicator_bdd {A : Type*} (E : A → Prop) (x : A) : 0 ≤ indicator E x ∧ indicator E x ≤ 1 := by
  classical
  by_cases h : E x <;> simp [h]

noncomputable def mass {A : Type*} (p : CycleLaw A) (E : A → Prop) : ℝ := p.average (indicator E)

lemma indicator_summable {A : Type*} (p : CycleLaw A) (E : A → Prop) :
    Summable (fun x => p.weight x * indicator E x) :=
  p.summable_bdd _ 1 (fun x => by rw [abs_of_nonneg (indicator_bdd E x).1]; exact (indicator_bdd E x).2)

lemma average_le {A : Type*} (p : CycleLaw A) {f g : A → ℝ} (h : ∀ x, f x ≤ g x)
    (hf : Summable (fun x => p.weight x * f x)) (hg : Summable (fun x => p.weight x * g x)) :
    p.average f ≤ p.average g :=
  hf.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)) hg

lemma mass_nonneg {A : Type*} (p : CycleLaw A) (E : A → Prop) : 0 ≤ p.mass E :=
  tsum_nonneg (fun x => mul_nonneg (p.nonneg x) (indicator_bdd E x).1)

lemma mass_le_one {A : Type*} (p : CycleLaw A) (E : A → Prop) : p.mass E ≤ 1 := by
  have h := p.average_le (fun x => (indicator_bdd E x).2) (p.indicator_summable E) (p.summable.mul_right 1)
  simpa only [mass, p.average_const] using h

lemma mass_mono {A : Type*} (p : CycleLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    p.mass E ≤ p.mass F := by
  classical
  apply p.average_le _ (p.indicator_summable E) (p.indicator_summable F)
  intro x
  by_cases hE : E x
  · simp [hE, h x hE]
  · simpa only [indicator_no hE] using (indicator_bdd F x).1

lemma mass_false {A : Type*} (p : CycleLaw A) {E : A → Prop} (h : ∀ x, ¬E x) : p.mass E = 0 := by
  unfold mass average
  simp only [indicator_no (h _), mul_zero, tsum_zero]

lemma mass_or_le_add {A : Type*} (p : CycleLaw A) (E F : A → Prop) :
    p.mass (fun x => E x ∨ F x) ≤ p.mass E + p.mass F := by
  classical
  unfold mass average
  rw [← (p.indicator_summable E).tsum_add (p.indicator_summable F)]
  apply (p.indicator_summable (fun x => E x ∨ F x)).tsum_le_tsum _
    ((p.indicator_summable E).add (p.indicator_summable F))
  intro x
  by_cases h₁ : E x <;> by_cases h₂ : F x <;>
    simp only [indicator, h₁, h₂, or_self, true_or, false_or, if_true, if_false, mul_one,
      mul_zero, zero_add, add_zero, le_refl, le_add_iff_nonneg_right, p.nonneg]

theorem iid_mass_succ {A : Type*} (p : CycleLaw A) (n : ℕ) (E : (Fin (n+1) → A) → Prop) :
    (p.iid (n+1)).mass E = p.average (fun x => (p.iid n).mass (fun w => E (Fin.cons x w))) := by
  unfold mass
  exact iid_average_succ p n _ 1 (fun x => by rw [abs_of_nonneg (indicator_bdd E x).1]; exact (indicator_bdd E x).2)

end CycleLaw
end BFAsymptotic
