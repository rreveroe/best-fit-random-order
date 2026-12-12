import BFAsymptotic.WarmThresholdStability
import BFAsymptotic.WarmSSInterface

namespace BFAsymptotic.WarmSampling
open CycleLaw
open scoped Classical

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

def cdf (p : CycleLaw A) (size : A → ℝ) (t : ℝ) : ℝ := p.mass (fun a => size a ≤ t)

def lowerSubCDF (p : CycleLaw A) (size : A → ℝ) (reserved : A → Prop) (t : ℝ) : ℝ :=
  p.mass (fun a => ¬ reserved a ∧ size a < t)

def pairCDF (p : CycleLaw A) (q : CycleLaw B) (s : A → ℝ) (t : B → ℝ) (z : ℝ) : ℝ :=
  p.average (fun a => cdf q t (z-s a))

theorem pairCDF_comm (p : CycleLaw A) (q : CycleLaw B) (s : A → ℝ) (t : B → ℝ) (z : ℝ) :
    pairCDF p q s t z = pairCDF q p t s z := by
  simp only [pairCDF,cdf,CycleLaw.mass,CycleLaw.average,tsum_fintype,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have h : indicator (fun b => t b ≤ z-s a) b = indicator (fun a => s a ≤ z-t b) a := by
    by_cases hp : t b ≤ z-s a
    · have hq : s a ≤ z-t b := by linarith only [hp]
      exact (show indicator (fun b => t b ≤ z-s a) b = 1 from indicator_yes hp).trans
        (show indicator (fun a => s a ≤ z-t b) a = 1 from indicator_yes hq).symm
    · have hq : ¬ s a ≤ z-t b := by intro hh; apply hp; linarith only [hh]
      exact (show indicator (fun b => t b ≤ z-s a) b = 0 from indicator_no hp).trans
        (show indicator (fun a => s a ≤ z-t b) a = 0 from indicator_no hq).symm
  rw [h]
  ring

private theorem avg_abs_diff (p : CycleLaw A) (f g : A → ℝ) (d : ℝ) (h : ∀ a, |f a-g a| ≤ d) :
    |p.average f-p.average g| ≤ d := by
  have he : p.average (fun a => f a-g a) = p.average f-p.average g := by
    simp only [CycleLaw.average,tsum_fintype,mul_sub,Finset.sum_sub_distrib]
  rw [← he]
  apply abs_le.mpr
  constructor
  · simpa only [CycleLaw.average_const] using finite_avg_mono p (fun a => (abs_le.mp (h a)).1)
  · simpa only [CycleLaw.average_const] using finite_avg_mono p (fun a => (abs_le.mp (h a)).2)

/-- Replacing the two coordinates of a sum half-line costs two CDF
errors, even on different finite label stocks. -/
theorem pairCDF_error (p : CycleLaw A) (q : CycleLaw B) (s : A → ℝ) (t : B → ℝ) (d z : ℝ)
    (h : ∀ u, |cdf p s u-cdf q t u| ≤ d) :
    |pairCDF p p s s z-pairCDF q q t t z| ≤ 2*d := by
  have h₁ : |pairCDF p p s s z-pairCDF p q s t z| ≤ d :=
    avg_abs_diff p _ _ d (fun a => h (z-s a))
  have h₂ : |pairCDF p q s t z-pairCDF q q t t z| ≤ d := by
    rw [pairCDF_comm p q s t z]
    exact avg_abs_diff q _ _ d (fun b => h (z-t b))
  have he : pairCDF p p s s z-pairCDF q q t t z =
      (pairCDF p p s s z-pairCDF p q s t z)+(pairCDF p q s t z-pairCDF q q t t z) := by ring
  rw [he]
  exact (abs_add_le ..).trans (by linarith only [h₁,h₂])

def lawThresholdProfile (p : CycleLaw A) (size : A → ℝ) (reserved : A → Prop) (z : ℝ) : ℝ :=
  pairCDF p p size size (1-z)+2*lowerSubCDF p size reserved z

def lawKappa (p : CycleLaw A) (size : A → ℝ) (reserved : A → Prop) : ℝ :=
  min 1 (⨅ z : Set.Icc (0:ℝ) 1, lawThresholdProfile p size reserved z.val)

private theorem lawProfile_bdd (p : CycleLaw A) (s : A → ℝ) (reserved : A → Prop) :
    BddBelow (Set.range fun z : Set.Icc (0:ℝ) 1 => lawThresholdProfile p s reserved z.val) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  unfold lawThresholdProfile pairCDF cdf
  have h := finite_avg_mono p (f := fun _ => 0) (fun a => p.mass_nonneg (fun b => s b ≤ 1-z.val-s a))
  rw [CycleLaw.average_const] at h
  exact add_nonneg h (mul_nonneg (by norm_num) (p.mass_nonneg _))

/-- Convert *subdistribution* errors on the ordinary small labels and
on the unreserved small labels into the weighted interface coefficient
error. When the remaining small mass is zero, the comparison coefficient
may be assigned arbitrarily and costs nothing. -/
theorem warm_weighted_kappa_error (q : CycleLaw A) (p : CycleLaw B) (s : A → ℝ) (t : B → ℝ)
    (markA : A → Prop) (markB : B → Prop) (pr total E E' : ℝ) (hpr : 0 ≤ pr)
    (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (hC : ∀ z, |pr*cdf q s z-total*cdf p t z| ≤ E)
    (hU : ∀ z, |pr*lowerSubCDF q s markA z-total*lowerSubCDF p t markB z| ≤ E') :
    pr*|lawKappa q s markA-lawKappa p t markB| ≤ 2*E+2*E'+4*|pr-total| := by
  have hc (z : ℝ) : pr*|cdf q s z-cdf p t z| ≤ E+|pr-total| := by
    have h := conditional_cdf_mass_error total pr (cdf p t z) (cdf q s z)
      ⟨p.mass_nonneg _,p.mass_le_one _⟩
    rw [abs_mul,abs_of_nonneg hpr] at h
    exact h.trans (add_le_add_right (hC z) _)
  have hu (z : ℝ) : pr*|lowerSubCDF q s markA z-lowerSubCDF p t markB z| ≤ E'+|pr-total| := by
    have h := conditional_cdf_mass_error total pr (lowerSubCDF p t markB z) (lowerSubCDF q s markA z)
      ⟨p.mass_nonneg _,p.mass_le_one _⟩
    rw [abs_mul,abs_of_nonneg hpr] at h
    exact h.trans (add_le_add_right (hU z) _)
  apply minimum_profile_mass_error _ _ (lawProfile_bdd q s markA) (lawProfile_bdd p t markB) pr _ hpr (by positivity)
  intro z
  by_cases hzero : pr = 0
  · simp only [hzero,zero_mul]
    positivity
  have hp : 0 < pr := lt_of_le_of_ne hpr (Ne.symm hzero)
  have hc' (x : ℝ) : |cdf q s x-cdf p t x| ≤ (E+|pr-total|)/pr :=
    (le_div_iff₀ hp).2 (by rw [mul_comm]; exact hc x)
  have hpair := pairCDF_error q p s t _ (1-z.val) hc'
  have hbound := mul_le_mul_of_nonneg_left hpair hpr
  have hconst : pr*(2*((E+|pr-total|)/pr)) = 2*(E+|pr-total|) := by field_simp [hzero]
  rw [hconst] at hbound
  have h := abs_add_le (pairCDF q q s s (1-z.val)-pairCDF p p t t (1-z.val))
    (2*(lowerSubCDF q s markA z.val-lowerSubCDF p t markB z.val))
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at h
  have hm := mul_le_mul_of_nonneg_left h hpr
  unfold lawThresholdProfile
  rw [show pairCDF q q s s (1-z.val)+2*lowerSubCDF q s markA z.val-
        (pairCDF p p t t (1-z.val)+2*lowerSubCDF p t markB z.val) =
      (pairCDF q q s s (1-z.val)-pairCDF p p t t (1-z.val))+
      2*(lowerSubCDF q s markA z.val-lowerSubCDF p t markB z.val) by ring]
  linarith only [hm,hbound,hu z.val]

theorem uniform_mass_fraction [Nonempty A] (P : A → Prop) : (uniformLaw A).mass P = populationFraction P := by
  simp only [CycleLaw.mass,CycleLaw.average,tsum_fintype,uniformLaw,← Finset.mul_sum]
  have h : (∑ a : A, indicator P a) = (((Finset.univ : Finset A).filter P).card:ℝ) := by
    classical
    calc
      _ = ∑ a : A, if P a then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : P a
        · simp [h]
        · simp [h]
      _ = _ := by simp [Finset.sum_ite]
  rw [h,populationFraction]
  ring

private theorem uniform_pairCDF [Nonempty A] (s : A → ℝ) (z : ℝ) :
    pairCDF (uniformLaw A) (uniformLaw A) s s z = populationFraction (fun p : A × A => s p.1+s p.2 ≤ z) := by
  rw [← uniform_mass_fraction]
  simp only [pairCDF,cdf,CycleLaw.mass,CycleLaw.average,tsum_fintype,Finset.mul_sum,
    Fintype.sum_prod_type,uniformLaw,Fintype.card_prod,Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : indicator (fun x => s x ≤ z-s a) b = indicator (fun p : A × A => s p.1+s p.2 ≤ z) (a,b) := by
    by_cases h : s b ≤ z-s a
    · have hh : s a+s b ≤ z := by linarith only [h]
      exact (show indicator (fun x => s x ≤ z-s a) b = 1 from indicator_yes h).trans
        (show indicator (fun p : A × A => s p.1+s p.2 ≤ z) (a,b) = 1 from indicator_yes hh).symm
    · have hh : ¬ s a+s b ≤ z := by intro hc; apply h; linarith only [hc]
      exact (show indicator (fun x => s x ≤ z-s a) b = 0 from indicator_no h).trans
        (show indicator (fun p : A × A => s p.1+s p.2 ≤ z) (a,b) = 0 from indicator_no hh).symm
  rw [he]
  ring

theorem uniform_law_kappa [Nonempty A] (size : A → ℝ) (reserved : A → Prop) :
    lawKappa (uniformLaw A) size reserved = ssKappa size reserved := by
  have h (z : ℝ) : lawThresholdProfile (uniformLaw A) size reserved z = ssProfile size reserved z := by
    unfold lawThresholdProfile ssProfile lowerSubCDF
    rw [uniform_pairCDF,uniform_mass_fraction]
    have he : (fun p : A × A => size p.1+size p.2 ≤ 1-z) = fun p => z ≤ pairRoom size p := by
      funext p
      apply propext
      unfold pairRoom
      constructor <;> intro h <;> linarith only [h]
    rw [he]
  simp only [lawKappa,ssKappa,h]

end
end BFAsymptotic.WarmSampling
