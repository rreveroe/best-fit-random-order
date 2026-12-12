import BFAsymptotic.ReturnNormalization
import BFAsymptotic.CountEvent
import BFAsymptotic.ConditioningError
import BFAsymptotic.TransferScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

namespace BFAsymptotic
open CycleLaw BFShared

/-- Bridge between the earlier explicit finite word weights and the actual
finite product law used for renewal words. -/
theorem iid_mass_finset {A : Type*} [Fintype A] (p : CycleLaw A) (n : ℕ) [DecidableEq A]
    (E : (Fin n → A) → Prop) [DecidablePred E] :
    (p.iid n).mass E = ∑ w with E w, wordWeight p.weight w := by
  classical
  unfold mass average
  rw [tsum_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  have h : (p.iid n).weight w = wordWeight p.weight w := p.iid_weight_prod n w
  by_cases he : E w
  · rw [indicator_yes he, if_pos he, mul_one, h]
  · rw [indicator_no he, if_neg he, mul_zero]

set_option maxHeartbeats 170000 in
/-- The amplification bound on the fixed-composition average itself.
The only tail probability on the right is the unconditioned iid one. -/
theorem fixed_composition_amplification (I : Instance) {A : Type*} [Fintype A] [DecidableEq A]
    (s : Label I → A) (size : A → ℝ) (hsize : ∀ i, I.size i = size (s i))
    (p : CycleLaw A) (hpos : ∀ a, 0 < p.weight a)
    (hcount : ∀ a, p.weight a * I.n = (Fintype.card {i // s i = a} : ℝ))
    (b x : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx : 0 ≤ x) :
    |expectedBins I - b*I.n| ≤ x + (I.n : ℝ)*((I.n+Fintype.card A-1).choose (Fintype.card A-1) : ℝ) *
      (p.iid I.n).mass (fun w => x < |((runFrom [] ((List.ofFn w).map size)).length : ℝ) - b*I.n|) := by
  classical
  let R := TypeWords s
  letI : Fintype R := Fintype.ofFinite R
  let f (w : Label I → A) : ℝ := (runFrom [] ((List.ofFn w).map size)).length
  let c : ℝ := b*I.n
  let D := (I.n+Fintype.card A-1).choose (Fintype.card A-1)
  let W (w : Label I → A) := wordWeight p.weight w
  let E (w : Label I → A) : Prop := x < |f w-c|
  have hpm : (∑ a, p.weight a) = 1 := by simpa only [tsum_fintype] using p.total
  have hD : 0 < D := by
    change 0 < (I.n+Fintype.card A-1).choose (Fintype.card A-1)
    have hc := Nat.sub_le_sub_right (Nat.le_add_left (Fintype.card A) I.n) 1
    exact Nat.choose_pos hc
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hden0 := @mean_type_mass A inferInstance inferInstance I.n I.n_pos s p.weight p.nonneg hpm hcount
  have hden : 1/(D : ℝ) ≤ ∑ w : R, W w.val := by
    unfold typeMass at hden0
    have hsame (h₁ h₂ : Fintype R) : @Finset.univ R h₁ = @Finset.univ R h₂ := by
      rw [Subsingleton.elim h₁ h₂]
    convert hden0 using 1
    exact Finset.sum_congr (hsame _ _) (fun _ _ => rfl)
  have hp : ∀ w, 0 ≤ W w := fun w => Finset.prod_nonneg (fun i _ => p.nonneg (w i))
  have hde : 0 < ∑ w : R, W w.val := (one_div_pos.mpr hDr).trans_le hden
  have hF (w : Label I → A) : |f w-c| ≤ I.n := by
    have h0 : 0 ≤ f w := Nat.cast_nonneg _
    have h1 : f w ≤ I.n := by
      unfold f
      exact_mod_cast (show (runFrom [] ((List.ofFn w).map size)).length ≤ I.n by
        simpa using shared_run_length_le [] ((List.ofFn w).map size))
    have h2 : 0 ≤ c := mul_nonneg hb0 (Nat.cast_nonneg _)
    have h3 : c ≤ I.n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg I.n)
    exact abs_le.mpr ⟨by linarith only [h0,h3], by linarith only [h1,h2]⟩
  have hcond : (∑ w : R, W w.val * f w.val)/(∑ w : R, W w.val) = expectedBins I := by
    have he := expected_bins_eq_conditioned_type I s p.weight hpos size hsize
    have hu (h₁ h₂ : Fintype R) : @Finset.univ R h₁ = @Finset.univ R h₂ := by rw [Subsingleton.elim h₁ h₂]
    refine Eq.trans ?_ he
    congr 1
    · exact Finset.sum_congr (hu _ _) (fun w _ => by dsimp [W,f]; rw [List.map_ofFn]; rfl)
    · exact Finset.sum_congr (hu _ _) (fun _ _ => rfl)
  have hbound := conditioned_mean_deviation (Finset.univ : Finset R) (fun w => W w.val) (fun w => f w.val) c x I.n hx
    (fun w _ => hp w.val) (fun w _ => hF w.val) hde
  rw [hcond] at hbound
  have hbad : (∑ w : R with E w.val, W w.val) ≤ (p.iid I.n).mass E := by
    rw [iid_mass_finset]
    let S := (Finset.univ : Finset (Label I → A)).filter (fun w => ∀ a,
      Fintype.card {i // w i = a} = Fintype.card {i // s i = a})
    have hh (w : Label I → A) : w ∈ S ↔ ∀ a,
        Fintype.card {i // w i = a} = Fintype.card {i // s i = a} := by simp [S]
    have he : (∑ w : R with E w.val, W w.val) = ∑ w ∈ S, (if E w then W w else 0) := by
      rw [Finset.sum_filter]
      exact (Finset.sum_subtype S hh (fun w => if E w then W w else 0)).symm
    rw [he]
    have hright : (∑ w with E w, wordWeight p.weight w) = ∑ w, if E w then W w else 0 := by
      rw [Finset.sum_filter]
    rw [hright]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro w _ _
    by_cases h : E w <;> simp [h, hp w]
  refine hbound.trans (add_le_add_left ?_ _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine ((div_le_div_iff_of_pos_right hde).mpr hbad).trans ?_
  apply (div_le_iff₀ hde).mpr
  have ha : 1 ≤ (D : ℝ) * ∑ w : R, W w.val := by
    have hh := (div_le_iff₀ hDr).mp hden
    rwa [mul_comm]
  calc
    _ = (p.iid I.n).mass E * 1 := by rw [mul_one]
    _ ≤ (p.iid I.n).mass E * ((D : ℝ) * ∑ w : R, W w.val) :=
      mul_le_mul_of_nonneg_left ha ((p.iid I.n).mass_nonneg E)
    _ = _ := by ring

/-- The pointwise likelihood region contains a genuine full-support
neighborhood of any positive finite letter law. -/
theorem full_support_tilt_neighborhood {A : Type*} [Fintype A] [Nonempty A]
    (p : CycleLaw A) (hp : ∀ v, 0 < p.weight v) (a : ℝ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p' : CycleLaw A, (∀ v, |p'.weight v-p.weight v| < δ) →
      (∀ v, 0 < p'.weight v) ∧ (∀ v, p'.weight v ≤ Real.exp (a/2)*p.weight v) := by
  classical
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image (Finset.univ : Finset A) p.weight Finset.univ_nonempty
  have hone : 1 < Real.exp (a/2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  let t := min 1 (Real.exp (a/2)-1)
  let δ := t*p.weight u/2
  have ht : 0 < t := lt_min zero_lt_one (sub_pos.mpr hone)
  refine ⟨δ, div_pos (mul_pos ht (hp u)) (by norm_num),fun p' hd => ⟨?_,?_⟩⟩
  · intro v
    have hδ : δ ≤ p.weight v := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (Real.exp (a/2)-1)) (hp u).le
      rw [one_mul] at h₁
      have h₂ := hu v (Finset.mem_univ _)
      dsimp [δ]; linarith only [h₁,h₂,hp u]
    have hh := (neg_le_abs (p'.weight v-p.weight v)).trans_lt (hd v)
    linarith only [hh,hδ]
  · intro v
    have hδ : δ ≤ (Real.exp (a/2)-1)*p.weight v := by
      have h₁ := mul_le_mul (min_le_right (1:ℝ) (Real.exp (a/2)-1)) (hu v (Finset.mem_univ _)) (hp u).le (sub_nonneg.mpr hone.le)
      have h₂ := mul_nonneg (sub_nonneg.mpr hone.le) (hp v).le
      dsimp [δ]; linarith only [h₁,h₂]
    have hh := (le_abs_self (p'.weight v-p.weight v)).trans_lt (hd v)
    nlinarith only [hh,hδ]

/-- Unconditioned finite mean bound, for comparison with the fixed type. -/
theorem iid_average_amplification {A : Type*} [Fintype A] [DecidableEq A]
    (p : CycleLaw A) (n : ℕ) (f : (Fin n → A) → ℝ) (b x : ℝ)
    (hx : 0 ≤ x) (hf : ∀ w, |f w-b| ≤ n) :
    |(p.iid n).average f-b| ≤ x + (n : ℝ)*(p.iid n).mass (fun w => x < |f w-b|) := by
  classical
  have htot : ∑ w : Fin n → A, wordWeight p.weight w = 1 := by
    simpa only [tsum_fintype, iid_weight_prod, wordWeight] using (p.iid n).total
  have hp : 0 < ∑ w : Fin n → A, wordWeight p.weight w := by rw [htot]; exact zero_lt_one
  have h := conditioned_mean_deviation Finset.univ (wordWeight p.weight) f b x n hx
    (fun w _ => Finset.prod_nonneg (fun j _ => p.nonneg (w j))) (fun w _ => hf w) hp
  have hAvg : (p.iid n).average f = ∑ w, wordWeight p.weight w * f w := by
    unfold average
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro w _
    rw [iid_weight_prod, wordWeight]
  rw [hAvg, iid_mass_finset]
  simpa only [htot, div_one] using h

/-- L4-C. A single recurring reference law with a summable exponential
moment controls the original iid BF cost uniformly for every dominated
letter law. The domination region contains a full-support neighborhood. -/
theorem iid_concentration {A : Type*} [Finite A] (p p' : CycleLaw A) (size : A → ℝ) (minimum : ℝ)
    (hm : ∀ a, minimum ≤ size a)
    (q : CycleLaw (ReturnWord size minimum)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a*returnTime u)))
    (hM : q.average (fun u => Real.exp (a*returnTime u)) ≤ M)
    (htilt : ∀ v, p'.weight v ≤ Real.exp (a/2) * p.weight v) :
    ∃ q' : CycleLaw (ReturnWord size minimum),
      (∀ u, q'.weight u = prefixWeight p' u.val) ∧
      0 ≤ cycleRate q' returnTime returnGain ∧ cycleRate q' returnTime returnGain ≤ 1 ∧
      0 < renewalGaussian (a/2) M ∧
      ∀ (n : ℕ), 0 < n → ∀ x : ℝ, 0 ≤ x → x ≤ n →
        (p'.iid n).mass (fun w => x < |((runFrom [] ((List.ofFn w).map size)).length : ℝ) -
          cycleRate q' returnTime returnGain*n|) ≤
        2*Real.exp (-(renewalGaussian (a/2) M)*x^2/n) + ((n+1 : ℕ) : ℝ)*M*Real.exp (-(a/4)*x) := by
  obtain ⟨q',hqw,hqS,hqM⟩ := tilted_complete_return p p' size minimum q hw a M ha hs hM htilt
  have ha2 : 0 < a/2 := by positivity
  have hcb := cycle_rate_centered q' returnTime returnGain (a/2) ha2 return_time_one_le
    (fun u => (return_gain_bounds u).1) (fun u => (return_gain_bounds u).2) hqS
  have main (n : ℕ) (hn : 0 < n) (x : ℝ) (hx0 : 0 ≤ x) (hxn : x ≤ n) :=
    iid_bins_tail_of_complete_cycles p' size minimum hm q' hqw (a/2) M ha2 hqS hqM n hn x hx0 hxn
  refine ⟨q',hqw,hcb.1,hcb.2.1,(main 1 (by decide) 0 le_rfl (by simp)).1,fun n hn x hx0 hxn => ?_⟩
  have he : a/2/2 = a/4 := by ring
  simpa only [he] using (main n hn x hx0 hxn).2

/-- L4. Uniform fixed-composition transfer over the dominated full-support
laws, with conditional event mass and the true shared cost. The reference
return normalization and exponential moment remain separate hypotheses. -/
theorem fixed_composition_transfer {A : Type*} [Fintype A] [DecidableEq A]
    (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ) (hm : ∀ v, minimum ≤ size v)
    (q : CycleLaw (ReturnWord size minimum)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a*returnTime u)))
    (hM : q.average (fun u => Real.exp (a*returnTime u)) ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ p' : CycleLaw A,
      (∀ v, 0 < p'.weight v) → (∀ v, p'.weight v ≤ Real.exp (a/2)*p.weight v) →
      ∃ q' : CycleLaw (ReturnWord size minimum), (∀ u, q'.weight u = prefixWeight p' u.val) ∧
        ∀ (I : Instance) (s : Label I → A),
          (∀ i, I.size i = size (s i)) →
          (∀ v, p'.weight v * (I.n : ℝ) = (Fintype.card {i // s i = v} : ℝ)) →
          |expectedBins I - cycleRate q' returnTime returnGain * I.n| ≤ C*transferScale I.n := by
  have hM0 := (tsum_nonneg (fun u => mul_nonneg (q.nonneg u) (Real.exp_nonneg (a*returnTime u)))).trans hM
  have hself : ∀ v, p.weight v ≤ Real.exp (a/2)*p.weight v := by
    intro v
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (p.nonneg v)
  obtain ⟨_,_,_,_,hc,_⟩ := iid_concentration p p size minimum hm q hw a M ha hs hM hself
  obtain ⟨C,hC,hbound⟩ := transfer_scale_bound (Fintype.card A) (renewalGaussian (a/2) M) (a/4) M hc (by positivity) hM0
  refine ⟨C,hC,fun p' hpos htilt => ?_⟩
  obtain ⟨q',hqw,hb0,hb1,_,htail⟩ := iid_concentration p p' size minimum hm q hw a M ha hs hM htilt
  refine ⟨q',hqw,fun I s hsize hcount => ?_⟩
  let b := cycleRate q' returnTime returnGain
  let f (x : ℝ) := (p'.iid I.n).mass (fun w => x < |((runFrom [] ((List.ofFn w).map size)).length : ℝ) - b*I.n|)
  let D := (I.n+Fintype.card A-1).choose (Fintype.card A-1)
  have hA (x : ℝ) (hx : 0 ≤ x) := fixed_composition_amplification I s size hsize p' hpos hcount b x hb0 hb1 hx
  have htop : |expectedBins I-b*I.n| ≤ I.n := by
    have hz : f I.n = 0 := by
      apply mass_false
      intro w hw'
      have h0 : (0 : ℝ) ≤ ((runFrom [] ((List.ofFn w).map size)).length : ℝ) := Nat.cast_nonneg _
      have h1 : ((runFrom [] ((List.ofFn w).map size)).length : ℝ) ≤ I.n := by
        exact_mod_cast (show (runFrom [] ((List.ofFn w).map size)).length ≤ I.n by
          simpa using shared_run_length_le [] ((List.ofFn w).map size))
      have hc0 : 0 ≤ b*I.n := mul_nonneg hb0 (Nat.cast_nonneg _)
      have hc1 : b*I.n ≤ I.n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg I.n)
      exact (not_lt_of_ge (abs_le.mpr ⟨by linarith only [h0,hc1], by linarith only [h1,hc0]⟩)) hw'
    have he := hA I.n (Nat.cast_nonneg _)
    change _ ≤ (I.n : ℝ) + (I.n : ℝ)*(D : ℝ)*f I.n at he
    simpa only [hz, mul_zero, add_zero] using he
  apply hbound I.n I.n_pos _ htop
  intro x hx hxn
  have he := hA x hx
  change _ ≤ x + (I.n : ℝ)*(D : ℝ)*f x at he
  apply he.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa only [Nat.cast_add, Nat.cast_one] using htail I.n I.n_pos x hx hxn

/-- The unconditioned iid mean obeys the same first-order error scale. This
uses unit mass, not the integer-mean composition condition. -/
theorem iid_mean_transfer {A : Type*} [Fintype A] [DecidableEq A]
    (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ) (hm : ∀ v, minimum ≤ size v)
    (q : CycleLaw (ReturnWord size minimum)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a*returnTime u)))
    (hM : q.average (fun u => Real.exp (a*returnTime u)) ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ p' : CycleLaw A, (∀ v, p'.weight v ≤ Real.exp (a/2)*p.weight v) →
      ∃ q' : CycleLaw (ReturnWord size minimum), (∀ u, q'.weight u = prefixWeight p' u.val) ∧
        ∀ (n : ℕ), 0 < n →
          |(p'.iid n).average (fun w => ((runFrom [] ((List.ofFn w).map size)).length : ℝ)) -
            cycleRate q' returnTime returnGain * n| ≤ C*transferScale n := by
  have hM0 := (tsum_nonneg (fun u => mul_nonneg (q.nonneg u) (Real.exp_nonneg (a*returnTime u)))).trans hM
  have hself : ∀ v, p.weight v ≤ Real.exp (a/2)*p.weight v := by
    intro v
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (p.nonneg v)
  obtain ⟨_,_,_,_,hc,_⟩ := iid_concentration p p size minimum hm q hw a M ha hs hM hself
  obtain ⟨C,hC,hbound⟩ := transfer_scale_bound 1 (renewalGaussian (a/2) M) (a/4) M hc (by positivity) hM0
  refine ⟨C,hC,fun p' htilt => ?_⟩
  obtain ⟨q',hqw,hb0,hb1,_,htail⟩ := iid_concentration p p' size minimum hm q hw a M ha hs hM htilt
  refine ⟨q',hqw,fun n hn => ?_⟩
  let b := cycleRate q' returnTime returnGain
  let f (w : Fin n → A) : ℝ := (runFrom [] ((List.ofFn w).map size)).length
  have hf (w : Fin n → A) : |f w-b*n| ≤ n := by
    have h0 : 0 ≤ f w := Nat.cast_nonneg _
    have h1 : f w ≤ n := by
      unfold f
      exact_mod_cast (show (runFrom [] ((List.ofFn w).map size)).length ≤ n by
        simpa using shared_run_length_le [] ((List.ofFn w).map size))
    have hc0 : 0 ≤ b*n := mul_nonneg hb0 (Nat.cast_nonneg _)
    have hc1 : b*n ≤ n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg n)
    exact abs_le.mpr ⟨by linarith only [h0,hc1], by linarith only [h1,hc0]⟩
  have htop : |(p'.iid n).average f-b*n| ≤ n := by
    have hz := (p'.iid n).mass_false (E := fun w => (n : ℝ) < |f w-b*n|) (fun w => not_lt_of_ge (hf w))
    simpa only [hz, mul_zero, add_zero] using iid_average_amplification p' n f (b*n) n (Nat.cast_nonneg _) hf
  apply hbound n hn _ htop
  intro x hx hxn
  have hA := iid_average_amplification p' n f (b*n) x hx hf
  have h := htail n hn x hx hxn
  have hD : (n+1-1).choose (1-1) = 1 := by simp
  rw [hD, Nat.cast_one, mul_one]
  exact hA.trans (add_le_add_left (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_one] using h) (Nat.cast_nonneg n)) _)

end BFAsymptotic
