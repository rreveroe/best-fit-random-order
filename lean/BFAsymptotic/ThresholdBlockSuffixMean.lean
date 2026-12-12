import BFAsymptotic.ThresholdSuffixBudget
import BFAsymptotic.WarmNewBins

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- Conditional averaging over a finite prefix key. The true law of a
nonempty fiber is its uniform word law; empty fibers are never evaluated. -/
def fiberMean {Ω K : Type*} [Fintype Ω] [DecidableEq K] (key : Ω → K) (f : Ω → ℝ) (k : K) : ℝ :=
  mean (fun ω : {x // key x = k} => f ω.val)

private theorem finite_mean_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    mean (fun x => f x-g x) = mean f-mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib,sub_div]

private theorem finite_mean_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    mean (fun ω => c*f ω) = c*mean f := by
  unfold mean
  rw [← Finset.mul_sum,mul_div_assoc]

/-- Centering by the true prefix-fiber mean annihilates every test
function constant on that fiber. This supplies the cross term needed
for the stopped maximum estimate. -/
theorem fiber_center_cross {Ω K : Type*} [Fintype Ω] [Nonempty Ω] [Fintype K] [DecidableEq K]
    (key : Ω → K) (f G : Ω → ℝ) (hG : ∀ ω ω', key ω = key ω' → G ω = G ω') :
    (uniformLaw Ω).average (fun ω => G ω*(f ω-fiberMean key f (key ω))) = 0 := by
  rw [uniform_average_mean]
  let R (ω : Ω) := G ω*(f ω-fiberMean key f (key ω))
  have h (k : K) (hk : Nonempty {ω // key ω = k}) :
      mean (fun ω : {x // key x = k} => R ω.val) = 0 := by
    let x := Classical.choice hk
    letI : Nonempty {ω // key ω = k} := hk
    have hF : (fun ω : {x // key x = k} => R ω.val) =
        fun ω : {x // key x = k} => G x.val*(f ω.val-fiberMean key f k) := by
      funext ω
      simp only [R,ω.property,hG ω.val x.val (ω.property.trans x.property.symm)]
    rw [hF,finite_mean_const_mul,finite_mean_sub,mean_const]
    change G x.val*(mean (fun v : {x // key x = k} => f v.val)-mean (fun v : {x // key x = k} => f v.val)) = 0
    rw [sub_self,mul_zero]
  apply le_antisymm
  · exact mean_le_of_fiber_mean_le key R 0 (fun k hk => (h k hk).le)
  · have he := mean_le_of_fiber_mean_le key (fun ω => -R ω) 0 (fun k hk => by
      rw [show (fun ω : {x // key x = k} => -R ω.val) = fun ω => (-1:ℝ)*R ω.val from funext (fun _ => by ring),
        finite_mean_const_mul,h k hk,mul_zero])
    rw [show (fun ω => -R ω) = fun ω => (-1:ℝ)*R ω from funext (fun _ => by ring),finite_mean_const_mul] at he
    linarith only [he]

private theorem center_bound {Ω K : Type*} [Fintype Ω] [DecidableEq K] (key : Ω → K) (f : Ω → ℝ) (b : ℝ)
    (hf : ∀ ω, |f ω| ≤ b) (ω : Ω) : |f ω-fiberMean key f (key ω)| ≤ 2*b := by
  let k := key ω
  letI : Nonempty {x // key x = k} := ⟨⟨ω,rfl⟩⟩
  have he : |fiberMean key f k| ≤ b := by
    apply abs_le.mpr
    constructor
    · rw [← mean_const (X := {x // key x = k}) (-b)]
      apply mean_mono
      intro x
      exact (abs_le.mp (hf x.val)).1
    · rw [← mean_const (X := {x // key x = k}) b]
      apply mean_mono
      intro x
      exact (abs_le.mp (hf x.val)).2
  exact (abs_sub _ _).trans (by linarith only [hf ω,he])

set_option maxHeartbeats 900000 in
/-- U4-S concentration on the deterministic block filtration. `score`
is the warm replacement cost minus the restricted block budget times
13/10. The supplied prefix means are those of the full deterministic
calendar. The cut is allowed to depend on the entire outcome. -/
theorem fixed_history_suffix_budget {Ω K : Type*} [Fintype Ω] [Nonempty Ω] [Fintype K] [DecidableEq K]
    (n : ℕ) (key : ℕ → Ω → K) (reward budget err : ℕ → Ω → ℝ) (b : ℝ)
    (keyPast : ∀ ⦃i j ω ω'⦄, i ≤ j → key j ω = key j ω' → key i ω = key i ω')
    (known : ∀ ⦃i ω ω'⦄, key (i+1) ω = key (i+1) ω' → reward i ω-budget i ω = reward i ω'-budget i ω')
    (bounded : ∀ i < n, ∀ ω, |reward i ω-budget i ω| ≤ b)
    (bias : ∀ i < n, ∀ ω, fiberMean (key i) (fun x => reward i x-budget i x) (key i ω) ≤ err i ω)
    (errNonneg : ∀ ω i, i < n → 0 ≤ err i ω)
    (cut : Ω → ℕ) (hc : ∀ ω, cut ω ≤ n) :
    (uniformLaw Ω).average (fun ω => suffixSum reward n (cut ω) ω) ≤
      (uniformLaw Ω).average (fun ω => suffixSum budget n (cut ω) ω)+
        (∑ i ∈ Finset.range n, (uniformLaw Ω).average (err i))+6*Real.sqrt (1+4*(n:ℝ)*b^2) := by
  let p := uniformLaw Ω
  let d (i : ℕ) (ω : Ω) := reward i ω-budget i ω-fiberMean (key i) (fun x => reward i x-budget i x) (key i ω)
  have hP (j : ℕ) (ω ω' : Ω) (H : key j ω = key j ω') (i : ℕ) (hi : i < j) : d i ω = d i ω' := by
    unfold d
    rw [known (keyPast hi H),keyPast hi.le H]
  have htest (a : ℝ) (j : ℕ) (ω ω' : Ω) (H : key j ω = key j ω') :
      (if notHit d a j ω then stoppedPartial d a j ω else 0) =
      (if notHit d a j ω' then stoppedPartial d a j ω' else 0) := by
    have he (k : ℕ) (hk : k ≤ j) : martPartial d k ω = martPartial d k ω' := by
      unfold martPartial
      exact Finset.sum_congr rfl (fun i hi => hP j ω ω' H i ((Finset.mem_range.mp hi).trans_le hk))
    have hh (k : ℕ) (hk : k ≤ j) : notHit d a k ω ↔ notHit d a k ω' := by
      unfold notHit
      constructor <;> intro h l hl
      · rw [← he l (hl.trans hk)]; exact h l hl
      · rw [he l (hl.trans hk)]; exact h l hl
    have hz : stoppedPartial d a j ω = stoppedPartial d a j ω' := by
      unfold stoppedPartial
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases h : notHit d a i ω
      · rw [if_pos h,if_pos ((hh i hi'.le).mp h),hP j ω ω' H i hi']
      · rw [if_neg h,if_neg (fun he => h ((hh i hi'.le).mpr he))]
    by_cases h : notHit d a j ω
    · rw [if_pos h,if_pos ((hh j le_rfl).mp h),hz]
    · rw [if_neg h,if_neg (fun he => h ((hh j le_rfl).mpr he))]
  have hcross (a : ℝ) (j : ℕ) (_ : j < n) :
      p.average (fun ω => if notHit d a j ω then stoppedPartial d a j ω*d j ω else 0) = 0 := by
    have h := fiber_center_cross (key j) (fun x => reward j x-budget j x)
      (fun ω => if notHit d a j ω then stoppedPartial d a j ω else 0) (htest a j)
    refine (congrArg p.average (funext (fun ω => ?_))).trans h
    change (if notHit d a j ω then stoppedPartial d a j ω*d j ω else 0) =
      (if notHit d a j ω then stoppedPartial d a j ω else 0)*d j ω
    split <;> simp_all
  have h := selected_suffix_charge_mean p reward budget err d n
    (fun ω i hi => by have he := bias i hi ω; dsimp only [d]; linarith only [he]) errNonneg hcross cut hc
  have hV : (∑ j ∈ Finset.range n, p.average (fun ω => (d j ω)^2)) ≤ 4*(n:ℝ)*b^2 := by
    have h := Finset.sum_le_sum (s := Finset.range n) (fun j hj => show p.average (fun ω => (d j ω)^2) ≤ 4*b^2 from by
      rw [← p.average_const (4*b^2)]
      apply finite_avg_mono
      intro ω
      have h := center_bound (key j) (fun x => reward j x-budget j x) b (bounded j (Finset.mem_range.mp hj)) ω
      change |d j ω| ≤ 2*b at h
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at h'
      nlinarith only [h'])
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    linarith only [h]
  have hM := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_left hV 1)) (by norm_num : (0:ℝ) ≤ 6)
  linarith only [h,hM]

/-- The exact finite uniform warm-start comparison on any fiber already
identified with a uniform order of its wide labels. The only semantic
assumptions here identify the two statistics with this warm replay and
its restricted budget, not a matching or any proposed expectation. -/
theorem warm_fiber_budget {Ω : Type*} [Fintype Ω]
    (J : Instance) (u : ℕ) (P : WarmClock.CausalPolicy (Label J) J.n u) (s : State)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) (e : Ω ≃ Order J) (reward budget : Ω → ℝ)
    (hr : ∀ ω, reward ω = warmNewCount J u P s (e ω))
    (hb : ∀ ω, (WarmSampling.OfflineBudget J:ℝ) ≤ budget ω) :
    mean (fun ω => reward ω-(13/10:ℝ)*budget ω) ≤ 2*(u:ℝ)+272*(1+(J.n:ℝ)^(7/8:ℝ)) := by
  have hw := warm_new_bins J u P s hs
  have hm := mean_mono (fun ω => show reward ω-(13/10:ℝ)*budget ω ≤
      (warmNewCount J u P s (e ω):ℝ)-(13/10:ℝ)*WarmSampling.OfflineBudget J from by
    rw [hr]; linarith only [hb ω])
  let f (π : Order J) := (warmNewCount J u P s π:ℝ)-(13/10:ℝ)*WarmSampling.OfflineBudget J
  change _ ≤ mean (fun ω => f (e ω)) at hm
  rw [mean_comp e] at hm
  dsimp only [f] at hm
  apply hm.trans
  rw [finite_mean_sub,mean_const]
  change mean (fun π => (warmNewCount J u P s π:ℝ)) ≤ _ at hw
  linarith only [hw]

/-- Averaging the real finer-mask estimates. The band count may vary
on a head-history fiber. It is evaluated on every path, and only its
mean on the coarse fiber appears in the output. -/
theorem average_refined_block_bias {Ω K : Type*} [Fintype Ω] [Nonempty Ω] [Fintype K] [DecidableEq K]
    (key : Ω → K) (reward budget band : Ω → ℝ) (scale : ℝ)
    (h : ∀ k, Nonempty {ω // key ω = k} →
      mean (fun ω : {ω // key ω = k} => reward ω.val-(13/10:ℝ)*budget ω.val-2*band ω.val) ≤ scale) :
    mean (fun ω => reward ω-(13/10:ℝ)*budget ω) ≤ 2*mean band+scale := by
  have hh := mean_le_of_fiber_mean_le key (fun ω => reward ω-(13/10:ℝ)*budget ω-2*band ω) scale h
  rw [finite_mean_sub,finite_mean_const_mul] at hh
  linarith only [hh]

end
end BFAsymptotic
