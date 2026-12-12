import BFAsymptotic.RenewalMeanLimit
import BFAsymptotic.ReplicaReturnMoment
import BFAsymptotic.LimitAssembly

namespace BFAsymptotic
open CycleLaw Filter BFShared LiveLayerBox

/-- A total indexing of the positive-copy instances, without a synthetic
zero-copy instance. The first entry is the one-copy witness. -/
noncomputable def replicaSequence (j : ℕ) : Instance := replicaInput (j+1) (Nat.zero_lt_succ j)

private theorem sequenceCount (j : ℕ) : (replicaSequence j).n = 5888*(j+1) := rfl
private theorem sequenceOpt (j : ℕ) : opt (replicaSequence j) = 1792*(j+1) :=
  replica_opt (j+1) (Nat.zero_lt_succ j)

private theorem sequenceCount_tendsto : Tendsto (fun j => (replicaSequence j).n) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨k,fun j hj => ?_⟩
  rw [sequenceCount]
  have hn := Nat.le_mul_of_pos_left (j+1) (by decide : 0 < 5888)
  omega

private theorem sequence_count_exact (j : ℕ) (a : ReplicaType) :
    replicaLetterLaw.weight a * ((replicaSequence j).n:ℝ) =
      (Fintype.card {i // replicaTypeAt (j+1) (i : Label (replicaSequence j)) = a} : ℝ) := by
  classical
  have he := replica_type_exact_mean (j+1) a
  have hc : Fintype.card {i : Label (replicaSequence j) // replicaTypeAt (j+1) i = a} =
      (∑ i : Fin (5888*(j+1)), if replicaTypeAt (j+1) i = a then 1 else 0 : ℕ) := by
    rw [Fintype.card_subtype, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : replicaTypeAt (j+1) i = a <;> simp [hh]
  have hr := congrArg (fun n : ℕ => (n:ℝ)) hc
  dsimp only at hr
  rw [hr,he,mul_comm]
  rfl

private theorem ratio_vs_mean (j : ℕ) :
    ratio (replicaSequence j) = (23/7:ℝ)*(expectedBins (replicaSequence j)/((replicaSequence j).n:ℝ)) := by
  unfold ratio
  rw [sequenceCount,sequenceOpt]
  push_cast
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  field_simp
  ring

/-- L3's renewal mean identity and the fixed-composition replica limit
are proved separately from the sign of the cycle excess. -/
theorem replica_mean_and_ratio_limit :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      Summable (fun u => q.weight u*returnTime u) ∧ Summable (fun u => q.weight u*returnGain u) ∧
      0 < q.average returnTime ∧
      Tendsto (fun n : ℕ => (replicaLetterLaw.iid n).average
        (fun w => ((runFrom [] ((List.ofFn w).map sizeOfType)).length : ℝ))/(n:ℝ)) atTop
        (nhds (cycleRate q returnTime returnGain)) ∧
      Tendsto (fun j => ratio (replicaSequence j)) atTop
        (nhds ((23/7:ℝ)*cycleRate q returnTime returnGain)) := by
  obtain ⟨q,hq,hs,hM,hT,ht,_,_⟩ := replica_reference_return
  have hg : Summable (fun u => q.weight u*returnGain u) :=
    Summable.of_nonneg_of_le (fun u => mul_nonneg (q.nonneg _) (return_gain_bounds u).1)
      (fun u => mul_le_mul_of_nonneg_left (return_gain_bounds u).2 (q.nonneg _)) hT
  have ha : 0 < Real.log (101/100:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨hi,C,_,hf⟩ := reference_mean_and_fixed_error replicaLetterLaw replica_prob_mass.1
    sizeOfType (minItem replicaScale) replica_min_item q hq _ _ ha hs hM
  have he : ∀ j, |expectedBins (replicaSequence j)-cycleRate q returnTime returnGain*((replicaSequence j).n:ℝ)| ≤
      C*transferScale (replicaSequence j).n := by
    intro j
    exact hf (replicaSequence j) (replicaTypeAt (j+1)) (replica_size_of_type (j+1) _) (sequence_count_exact j)
  have hl := normalized_mean_tendsto sequenceCount_tendsto (Eventually.of_forall he)
  refine ⟨q,hq,hT,hg,zero_lt_one.trans_le ht,hi,?_⟩
  simpa only [Function.comp_apply, ratio_vs_mean] using hl.const_mul (23/7:ℝ)

/-- Cofinal transfer from the *actual* fixed-composition replica limit,
using a strict intermediate level rather than claiming all opt layers. -/
theorem replica_limit_le_rho (L : ℝ) (h : Tendsto (fun j => ratio (replicaSequence j)) atTop (nhds L)) :
    L ≤ rhoInf := by
  by_contra! ha
  let t := (L+rhoInf)/2
  have ht₁ : rhoInf < t := by dsimp [t]; linarith only [ha]
  have ht₂ : t < L := by dsimp [t]; linarith only [ha]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds ht₂))
  have hr : t ≤ rhoInf := le_rho_of_cofinal_witnesses t (by
    intro K
    let j := max N K
    refine ⟨replicaSequence j, ?_, (hN j (le_max_left _ _)).le⟩
    rw [sequenceOpt]
    have h₀ : K ≤ j := le_max_right _ _
    have h₁ := Nat.le_mul_of_pos_left (j+1) (by decide : 0 < 1792)
    omega)
  exact not_lt_of_ge hr ht₁

/-- Remaining obligation for the lower main statement is a positive
excess for the normalized reference cycle. No index value is assumed. -/
theorem lower_of_replica_cycle_excess
    (h : ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      0 < q.average (fun u => returnGain u-(49/138:ℝ)*returnTime u)) :
    (7/6:ℝ) < rhoInf := by
  obtain ⟨q,hq,ht,hg,hpos,_,hlim⟩ := replica_mean_and_ratio_limit
  obtain ⟨q',hq',hh⟩ := h
  rw [complete_cycle_law_unique replicaLetterLaw sizeOfType (minItem replicaScale) q' q hq' hq] at hh
  have hc := cycle_rate_gt_of_signed_mean q returnTime returnGain (49/138) ht hg hpos hh
  have hr := mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ) < 23/7)
  exact (show (7/6:ℝ) < (23/7:ℝ)*cycleRate q returnTime returnGain from by norm_num at hr ⊢; exact hr).trans_le
    (replica_limit_le_rho _ hlim)

end BFAsymptotic
