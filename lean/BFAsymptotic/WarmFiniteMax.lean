import BFAsymptotic.WarmMaskLaw
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

namespace BFAsymptotic.WarmSampling
open CycleLaw
open scoped Classical

noncomputable section

variable {A : Type*} [Fintype A]

theorem finite_avg_mono (p : CycleLaw A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    p.average f ≤ p.average g := p.average_le h Summable.of_finite Summable.of_finite

theorem finite_avg_add (p : CycleLaw A) (f g : A → ℝ) :
    p.average (fun x => f x + g x) = p.average f + p.average g := by
  simp only [CycleLaw.average,tsum_fintype,mul_add,Finset.sum_add_distrib]

theorem finite_avg_scale (p : CycleLaw A) (c : ℝ) (f : A → ℝ) :
    p.average (fun x => c*f x) = c*p.average f := by
  simp only [CycleLaw.average,tsum_fintype,Finset.mul_sum,mul_left_comm]

theorem finite_avg_sum {J : Type*} (p : CycleLaw A) (s : Finset J) (f : J → A → ℝ) :
    p.average (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, p.average (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CycleLaw.average_const]
  | @insert j s h ih => simp only [Finset.sum_insert h,finite_avg_add,ih]

/-- Largest absolute partial sum, including the starting point. Its time
index is the count of independent samples, not a chosen stopping time. -/
def prefixPeak (z : A → ℝ) : (n : ℕ) → ℝ → (Fin n → A) → ℝ
  | 0,x,_ => |x|
  | n+1,x,w => max |x| (prefixPeak z n (x+z (w 0)) (Fin.tail w))

omit [Fintype A] in
theorem prefixPeak_nonneg (z : A → ℝ) (n : ℕ) (x : ℝ) (w : Fin n → A) :
    0 ≤ prefixPeak z n x w := by
  cases n with
  | zero => exact abs_nonneg _
  | succ n => exact (abs_nonneg _).trans (le_max_left _ _)

def prefixSum (z : A → ℝ) {n : ℕ} (w : Fin n → A) (j : ℕ) : ℝ :=
  (((List.ofFn w).take j).map z).sum

omit [Fintype A] in
/-- The recursion bounds every ordinary prefix on the original clock. -/
theorem prefixSum_abs_le_peak (z : A → ℝ) (n : ℕ) (x : ℝ) (w : Fin n → A) (j : ℕ) :
    |x+prefixSum z w j| ≤ prefixPeak z n x w := by
  induction n generalizing x j with
  | zero => simp [prefixSum,prefixPeak]
  | succ n ih =>
    cases j with
    | zero => simp [prefixSum,prefixPeak]
    | succ j =>
      have h := ih (x+z (w 0)) (Fin.tail w) j
      have he : prefixSum z w (j+1) = z (w 0)+prefixSum z (Fin.tail w) j := by
        simp [prefixSum,List.ofFn_succ]
        rfl
      rw [he,← add_assoc]
      exact h.trans (le_max_right _ _)

private theorem avg_square_restart (p : CycleLaw A) (z : A → ℝ) (h0 : p.average z = 0)
    (x : ℝ) (n : ℕ) :
    p.average (fun a => (x+z a)^2+(n:ℝ)*p.average (fun b => (z b)^2)) =
      x^2+(n+1:ℕ)*(p.average (fun b => (z b)^2)) := by
  have h : (fun a => (x+z a)^2+(n:ℝ)*p.average (fun b => (z b)^2)) =
      fun a => (x^2+2*x*z a)+(z a)^2+(n:ℝ)*p.average (fun b => (z b)^2) := by funext a; ring
  rw [h,finite_avg_add,finite_avg_add,finite_avg_add,finite_avg_scale,h0]
  simp only [CycleLaw.average_const,Nat.cast_succ]
  ring

/-- Finite Kolmogorov bound. At a hit the squared start already pays;
otherwise condition on the first independent draw. The cross term
vanishes by centering, without conditioning on a successful match. -/
theorem iid_prefix_peak_tail (p : CycleLaw A) (z : A → ℝ) (h0 : p.average z = 0)
    (n : ℕ) (x a : ℝ) (ha : 0 < a) :
    a^2*(p.iid n).mass (fun w => a ≤ prefixPeak z n x w) ≤
      x^2+(n:ℝ)*p.average (fun c => (z c)^2) := by
  have hv : 0 ≤ p.average (fun c => (z c)^2) := by
    simpa only [CycleLaw.average_const] using (finite_avg_mono p (fun _ => sq_nonneg (z _)))
  induction n generalizing x with
  | zero =>
    by_cases h : a ≤ |x|
    · have hq : a^2 ≤ x^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ ha.le h _
      have he : indicator (fun w : Fin 0 → A => a ≤ prefixPeak z 0 x w) = fun _ => 1 :=
        funext (fun _ => indicator_yes h)
      simpa only [CycleLaw.mass,he,CycleLaw.average_const,mul_one,Nat.cast_zero,zero_mul,add_zero] using hq
    · have he : indicator (fun w : Fin 0 → A => a ≤ prefixPeak z 0 x w) = fun _ => 0 :=
        funext (fun _ => indicator_no h)
      simp only [CycleLaw.mass,he,CycleLaw.average_const,mul_zero,Nat.cast_zero,zero_mul,add_zero]
      exact sq_nonneg _
  | succ n ih =>
    by_cases h : a ≤ |x|
    · have hq : a^2 ≤ x^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ ha.le h _
      have hr := mul_le_mul_of_nonneg_left ((p.iid (n+1)).mass_le_one (fun w => a ≤ prefixPeak z (n+1) x w)) (sq_nonneg a)
      rw [mul_one] at hr
      exact hr.trans (hq.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hv)))
    · rw [iid_mass_succ p n]
      have he (c : A) (w : Fin n → A) :
          a ≤ prefixPeak z (n+1) x (Fin.cons c w) ↔ a ≤ prefixPeak z n (x+z c) w := by
        simp [prefixPeak,h]
      simp only [he]
      rw [← finite_avg_scale,← avg_square_restart p z h0 x n]
      exact finite_avg_mono p (fun c => ih (x+z c))

private theorem recip_sq_sum_le_two (n : ℕ) : (∑ j ∈ Finset.range n, 1/((j:ℝ)+1)^2) ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h : (∑ j ∈ Finset.range (n+1), 1/((j:ℝ)+1)^2) ≤ 2-1/((n:ℝ)+1) := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ]
        push_cast
        have haux : 1/((n:ℝ)+1+1)^2 ≤ 1/((n:ℝ)+1)-1/((n:ℝ)+1+1) := by
          have hp : 0 < (n:ℝ)+1 := by positivity
          have hq : 0 < (n:ℝ)+1+1 := by positivity
          field_simp [hp.ne',hq.ne']
          nlinarith only [hp]
        linarith only [haux,ih]
    exact h.trans (sub_le_self _ (by positivity))

/-- A finite tail-to-mean conversion. It sums all predetermined grid
levels, never a subsequence selected according to the observed peak. -/
theorem mean_of_square_tail (p : CycleLaw A) [Nonempty A] (f : A → ℝ) (v : ℝ)
    (hV : 0 ≤ v) (hf : ∀ x, 0 ≤ f x)
    (htail : ∀ t>0, t^2*p.mass (fun x => t ≤ f x) ≤ v) :
    p.average f ≤ 3*Real.sqrt (1+v) := by
  let d := Real.sqrt (1+v)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd2 : d^2 = 1+v := Real.sq_sqrt (by linarith)
  let H := ⌈(Finset.univ.image f).max' (Finset.univ_nonempty.image f)/d⌉₊
  have hpoint (x : A) : f x ≤ d + d*(∑ j ∈ Finset.range H, indicator (fun y => ((j:ℝ)+1)*d ≤ f y) x) := by
    let k := ⌊f x/d⌋₊
    have hnon : 0 ≤ f x/d := div_nonneg (hf x) hd.le
    have hk : (k:ℝ) ≤ f x/d := Nat.floor_le hnon
    have hupper : f x/d < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hH : k ≤ H := by
      have hm : f x ≤ (Finset.univ.image f).max' (Finset.univ_nonempty.image f) :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
      exact_mod_cast hk.trans ((div_le_div_of_nonneg_right hm hd.le).trans (Nat.le_ceil _))
    have hs : (k:ℝ) ≤ ∑ j ∈ Finset.range H, indicator (fun y => ((j:ℝ)+1)*d ≤ f y) x := by
      have hsub : Finset.range k ⊆ Finset.range H := Finset.range_mono hH
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (indicator_bdd _ _).1))
      apply le_of_eq
      calc
        _ = ∑ _ ∈ Finset.range k, (1:ℝ) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          have hle : (j:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
          exact (indicator_yes ((le_div_iff₀ hd).mp (hle.trans hk))).symm
    have ht := (div_lt_iff₀ hd).mp hupper
    have hm := mul_le_mul_of_nonneg_right hs hd.le
    linarith only [ht,hm]
  have hb := finite_avg_mono p hpoint
  rw [finite_avg_add,finite_avg_scale,finite_avg_sum,CycleLaw.average_const] at hb
  have hmass : (∑ j ∈ Finset.range H, p.mass (fun x => ((j:ℝ)+1)*d ≤ f x)) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range H, 1/((j:ℝ)+1)^2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
        have ht := htail (((j:ℝ)+1)*d) (mul_pos hj hd)
        rw [mul_pow,hd2] at ht
        have hle : (((j:ℝ)+1)^2)*p.mass (fun x => ((j:ℝ)+1)*d ≤ f x) ≤ 1 := by
          have hp := p.mass_nonneg (fun x => ((j:ℝ)+1)*d ≤ f x)
          have hval := mul_nonneg (sq_nonneg ((j:ℝ)+1)) hp
          by_contra! hh
          nlinarith only [ht,hV,hh,mul_nonneg hV (sub_nonneg.mpr hh.le)]
        rw [le_div_iff₀ (pow_pos hj _),mul_comm]
        exact hle
      _ ≤ 2 := recip_sq_sum_le_two H
  have he := mul_le_mul_of_nonneg_left hmass hd.le
  change p.average f ≤ 3*d
  change p.average f ≤ d+d*(∑ j ∈ Finset.range H, p.mass (fun x => ((j:ℝ)+1)*d ≤ f x)) at hb
  linarith only [hb,he]

/-- Type-count-free expected maximum of a centered finite iid walk. -/
theorem iid_prefix_peak_mean {A : Type*} [Fintype A] [Nonempty A] (p : CycleLaw A) (z : A → ℝ)
    (hz : p.average z = 0) (n : ℕ) :
    (p.iid n).average (prefixPeak z n 0) ≤ 3*Real.sqrt (1+(n:ℝ)*p.average (fun x => (z x)^2)) := by
  have hv : 0 ≤ p.average (fun x => (z x)^2) := by
    have h := finite_avg_mono p (f := fun _ => 0) (fun x => sq_nonneg (z x))
    simpa only [CycleLaw.average_const] using h
  apply mean_of_square_tail _ _ _ (mul_nonneg (Nat.cast_nonneg _) hv) (prefixPeak_nonneg z n 0)
  intro t ht
  simpa using iid_prefix_peak_tail p z hz n 0 t ht

end
end BFAsymptotic.WarmSampling
