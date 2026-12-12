import BFAsymptotic.ArrivalLaw
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

namespace BFAsymptotic
open CycleLaw Filter

/-- The event of no positive first return observable in the first n arrivals. -/
def NoObservedReturn {A : Type*} (size : A → ℝ) (minimum : ℝ) {n : ℕ} (w : Fin n → A) : Prop :=
  ¬ ∃ u : ReturnWord size minimum, u.val <+: List.ofFn w

theorem bounded_return_finite {A : Type*} [Finite A] (size : A → ℝ) (m : ℝ) (n : ℕ) :
    Finite {u : ReturnWord size m // u.val.length ≤ n} := by
  let B := {u : ReturnWord size m // u.val.length ≤ n}
  let f (u : B) : Σ k : Fin (n+1), Fin k.val → A :=
    ⟨⟨u.val.val.length, Nat.lt_succ_of_le u.property⟩, u.val.val.get⟩
  apply Finite.of_injective f
  intro u v h
  have hl := congrArg (fun x : Σ k : Fin (n+1), Fin k.val → A => List.ofFn x.2) h
  apply Subtype.ext
  apply Subtype.ext
  simpa only [f, List.ofFn_get] using hl

theorem finite_return_mass {A : Type*} [Finite A] (p : CycleLaw A) (size : A → ℝ) (m : ℝ) (n : ℕ) :
    (∑' u : {u : ReturnWord size m // u.val.length ≤ n}, prefixWeight p u.val.val) =
      (p.iid n).mass (fun w => ∃ u : ReturnWord size m, u.val <+: List.ofFn w) := by
  classical
  letI := bounded_return_finite size m n
  letI := Fintype.ofFinite {u : ReturnWord size m // u.val.length ≤ n}
  rw [tsum_fintype]
  have he (u : {u : ReturnWord size m // u.val.length ≤ n}) :
      (p.iid n).mass (fun w => u.val.val <+: List.ofFn w) = prefixWeight p u.val.val :=
    iid_prefix_cylinder_mass p u.val.val n u.property
  simp_rw [← he]
  apply mass_disjoint_sum_eq
  · intro i _ j _ w hi hj
    apply Subtype.ext; apply Subtype.ext
    rcases prefix_comparable hi hj with hp | hp
    · exact first_return_prefix_unique i.val.property j.val.property hp
    · exact (first_return_prefix_unique j.val.property i.val.property hp).symm
  · intro w
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨⟨u,by simpa using hu.length_le⟩, Finset.mem_univ _, hu⟩
    · rintro ⟨u,_,hu⟩
      exact ⟨u.val,hu⟩

lemma return_weight_nonneg {A : Type*} (p : CycleLaw A) (size : A → ℝ) (m : ℝ)
    (u : ReturnWord size m) : 0 ≤ prefixWeight p u.val := by
  rw [← iid_prefix_cylinder_mass p u.val u.val.length le_rfl]
  exact (p.iid _).mass_nonneg _

private lemma partition_return_weights {A : Type*} (p : CycleLaw A) (size : A → ℝ) (m : ℝ) (n : ℕ)
    (h : Summable (fun u : ReturnWord size m => prefixWeight p u.val)) :
    (∑' u : {u : ReturnWord size m // u.val.length ≤ n}, prefixWeight p u.val.val) +
    (∑' u : {u : ReturnWord size m // n < u.val.length}, prefixWeight p u.val.val) =
      ∑' u : ReturnWord size m, prefixWeight p u.val := by
  classical
  let P : Set (ReturnWord size m) := {u | u.val.length ≤ n}
  let S : Set (ReturnWord size m) := {u | n < u.val.length}
  let f (u : ReturnWord size m) := prefixWeight p u.val
  change (∑' u : P, f u.val) + (∑' u : S, f u.val) = ∑' u, f u
  rw [tsum_subtype P f, tsum_subtype S f]
  have hs₁ : Summable (P.indicator f) := Summable.of_nonneg_of_le
    (fun u => by by_cases hu : u ∈ P <;> simp [Set.indicator, hu, f, return_weight_nonneg])
    (fun u => by by_cases hu : u ∈ P <;> simp [Set.indicator, hu, f, return_weight_nonneg]) h
  have hs₂ : Summable (S.indicator f) := Summable.of_nonneg_of_le
    (fun u => by by_cases hu : u ∈ S <;> simp [Set.indicator, hu, f, return_weight_nonneg])
    (fun u => by by_cases hu : u ∈ S <;> simp [Set.indicator, hu, f, return_weight_nonneg]) h
  rw [← hs₁.tsum_add hs₂]
  apply tsum_congr
  intro u
  by_cases hu : u.val.length ≤ n
  · have p : u ∈ P := hu
    have s : u ∉ S := fun v => (not_lt_of_ge hu) v
    simp only [Set.indicator_of_mem p, Set.indicator_of_notMem s, add_zero]
  · have p : u ∉ P := hu
    have s : u ∈ S := Nat.lt_of_not_ge hu
    simp only [Set.indicator_of_notMem p, Set.indicator_of_mem s, zero_add]

/-- For a normalized complete-return law, survival at a finite arrival
horizon is exactly the mass of complete words longer than the horizon. -/
theorem no_observed_return_eq_tail {A : Type*} [Finite A] (p : CycleLaw A) (size : A → ℝ) (m : ℝ)
    (n : ℕ) (q : CycleLaw (ReturnWord size m)) (hweight : ∀ u, q.weight u = prefixWeight p u.val) :
    (p.iid n).mass (NoObservedReturn size m) =
      ∑' u : {u : ReturnWord size m // n < u.val.length}, prefixWeight p u.val.val := by
  unfold NoObservedReturn
  rw [mass_complement, ← finite_return_mass]
  have ht := partition_return_weights p size m n (by simpa only [← hweight] using q.summable)
  rw [← (show (∑' u : ReturnWord size m, prefixWeight p u.val) = 1 from by simpa only [← hweight] using q.total)]
  linarith only [ht]

theorem return_tail_bound {A : Type*} [Finite A] (p : CycleLaw A) (size : A → ℝ) (m : ℝ)
    (n : ℕ) (q : CycleLaw (ReturnWord size m)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a * returnTime u)))
    (hM : q.average (fun u => Real.exp (a * returnTime u)) ≤ M) :
    (p.iid n).mass (NoObservedReturn size m) ≤ M * Real.exp (-a*n) := by
  rw [no_observed_return_eq_tail p size m n q hw]
  let F (u : ReturnWord size m) := q.weight u * Real.exp (a*returnTime u)
  let S : Set (ReturnWord size m) := {u | n < u.val.length}
  have hS : Summable (fun u : S => prefixWeight p u.val.val) := by
    simpa only [Function.comp_apply, ← hw] using q.summable.subtype S
  have hpos := Real.exp_nonneg (-a*n)
  have hc (u : S) : prefixWeight p u.val.val ≤ Real.exp (-a*n) * F u.val := by
    unfold F
    rw [← hw, mul_left_comm, ← Real.exp_add]
    conv_lhs => rw [← mul_one (q.weight u.val)]
    apply mul_le_mul_of_nonneg_left _ (q.nonneg _)
    apply Real.one_le_exp
    have hn : (n : ℝ) ≤ returnTime u.val := by
      unfold returnTime
      exact_mod_cast (Nat.le_of_lt u.property)
    nlinarith only [mul_le_mul_of_nonneg_left hn ha.le]
  have h := hS.tsum_le_tsum hc ((hs.subtype S).mul_left (Real.exp (-a*n)))
  rw [tsum_mul_left] at h
  refine h.trans ?_
  rw [mul_comm M]
  apply mul_le_mul_of_nonneg_left _ hpos
  refine le_trans ?_ hM
  rw [tsum_subtype S F]
  apply Summable.tsum_le_tsum _ _ hs
  · intro u
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      exact mul_nonneg (q.nonneg _) (Real.exp_nonneg _)
  · apply Summable.of_nonneg_of_le _ _ hs
    · intro u
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]; exact mul_nonneg (q.nonneg _) (Real.exp_nonneg _)
      · rw [Set.indicator_of_notMem hu]
    · intro u
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; exact mul_nonneg (q.nonneg _) (Real.exp_nonneg _)

/-- L4-NORMALIZE. A nearby word law also returns with total mass one. The
reference normalization and summable length moment are explicit hypotheses. -/
theorem tilted_complete_return {A : Type*} [Finite A] (p p' : CycleLaw A) (size : A → ℝ) (m : ℝ)
    (q : CycleLaw (ReturnWord size m)) (hw : ∀ u, q.weight u = prefixWeight p u.val)
    (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a * returnTime u)))
    (hM : q.average (fun u => Real.exp (a * returnTime u)) ≤ M)
    (htilt : ∀ v, p'.weight v ≤ Real.exp (a/2) * p.weight v) :
    ∃ q' : CycleLaw (ReturnWord size m),
      (∀ u, q'.weight u = prefixWeight p' u.val) ∧
      Summable (fun u => q'.weight u * Real.exp ((a/2)*returnTime u)) ∧
      q'.average (fun u => Real.exp ((a/2)*returnTime u)) ≤ M := by
  classical
  obtain ⟨hmoment, hle⟩ := return_word_moment_le p p' size m a htilt (by simpa only [returnTime, hw] using hs)
  let f (u : ReturnWord size m) := prefixWeight p' u.val
  have hnon (u : ReturnWord size m) : 0 ≤ f u := return_weight_nonneg p' size m u
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le hnon _ hmoment
    intro u
    have he : 1 ≤ Real.exp ((a/2)*(u.val.length : ℝ)) := Real.one_le_exp (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hnon u)
  have hshort (n : ℕ) := finite_return_mass p' size m n
  have hshort_le (n : ℕ) : (∑' u : {u : ReturnWord size m // u.val.length ≤ n}, f u.val) ≤ ∑' u, f u := by
    have hh := partition_return_weights p' size m n hsum
    rw [← hh]
    exact le_add_of_nonneg_right (tsum_nonneg (fun u => hnon u.val))
  have hup : (∑' u, f u) ≤ 1 := by
    apply hsum.tsum_le_of_sum_le
    intro S
    let n := ∑ u ∈ S, u.val.length
    have hlen (u : ReturnWord size m) (hu : u ∈ S) : u.val.length ≤ n :=
      Finset.single_le_sum (fun v _ => Nat.zero_le v.val.length) hu
    let C (u : ReturnWord size m) (w : Fin n → A) := u.val <+: List.ofFn w
    have he (u : ReturnWord size m) (hu : u ∈ S) : f u = (p'.iid n).mass (C u) :=
      (iid_prefix_cylinder_mass p' _ n (hlen u hu)).symm
    rw [Finset.sum_congr rfl (fun i hi => he i hi)]
    apply (mass_disjoint_sum_le (p'.iid n) S C (fun _ => True) ?_ (fun _ _ _ _ => trivial)).trans
      ((p'.iid n).mass_le_one _)
    intro u _ v _ w hu hv
    apply Subtype.ext
    rcases prefix_comparable hu hv with h | h
    · exact first_return_prefix_unique u.property v.property h
    · exact (first_return_prefix_unique v.property u.property h).symm
  have survival (n : ℕ) : (p'.iid n).mass (NoObservedReturn size m) ≤ M * Real.exp (-(a/2)*n) := by
    have h := iid_event_likelihood_le p p' (a/2) htilt n (NoObservedReturn size m)
    refine h.trans ((mul_le_mul_of_nonneg_left (return_tail_bound p size m n q hw a M ha hs hM)
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    congr 1
    ring
  have hlow : 1 ≤ ∑' u, f u := by
    by_contra! hh
    let ε := 1 - ∑' u, f u
    have hε : 0 < ε := sub_pos.mpr hh
    obtain ⟨n,hn⟩ := exists_nat_gt ((M/ε)/(a/2))
    have hsmall : M * Real.exp (-(a/2)*(n : ℝ)) < ε := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (div_lt_iff₀ (Real.exp_pos _)).2
      have h1 := (div_lt_iff₀ (show 0 < a/2 by positivity)).mp hn
      have h2 := (div_lt_iff₀ hε).mp h1
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a/2)*(n : ℝ))) hε.le
      nlinarith only [h2,h3,hε]
    have hneg := survival n
    unfold NoObservedReturn at hneg
    rw [mass_complement, ← hshort n] at hneg
    have hshort := hshort_le n
    dsimp [ε] at hsmall
    linarith only [hsmall,hshort,hneg]
  let q' := completeCycleLaw p' size m hsum (le_antisymm hup hlow)
  refine ⟨q', fun _ => rfl, hmoment, ?_⟩
  exact hle.trans (by simpa only [average, hw, returnTime] using hM)

end BFAsymptotic
