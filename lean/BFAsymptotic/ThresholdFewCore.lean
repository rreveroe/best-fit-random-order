import BFAsymptotic.ThresholdActualSuffix
import BFAsymptotic.ThresholdVolumeBridge

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- Relate a score prefix in the permutation clock to the original
read word, keeping filler labels in the same time domain. -/
theorem prefix_score_sum (I : Instance) (π : Order I) (a : Label I → ℝ) (k : ℕ) (hk : k ≤ I.n) :
    permPrefix a k π = (((word I π).take k).map a).sum := by
  induction k with
  | zero => simp [permPrefix]
  | succ k ih =>
    have hi : k < I.n := Nat.lt_of_succ_le hk
    have hi' : k < (word I π).length := by simpa [word] using hi
    rw [permPrefix_step hi,ih hi.le,List.take_succ_eq_append_getElem hi',List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,word,List.getElem_ofFn]

private theorem state_sum_big (s : State) (c : ℝ) (hc : ∀ x ∈ s, c ≤ x) : (s.length:ℝ)*c ≤ s.sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hx := hc x (by simp)
    have h := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.sum_cons]
    linarith only [hx,h]

def quarterMark (I : Instance) (i : Label I) : ℝ := markScore (fun a => (1/4:ℝ) < I.size a) i

def coreMass (I : Instance) : ℕ := coreCount I.size (1/4)

def quarterRaw (I : Instance) (i : Label I) : ℝ := (4/3:ℝ)*I.size i-quarterMark I i

def fewCoreScore (I : Instance) (i : Label I) : ℝ := quarterRaw I i-((4/3:ℝ)*volume I-coreMass I)/(I.n:ℝ)

theorem quarterMark_sum (I : Instance) : (∑ i, quarterMark I i) = (coreMass I:ℝ) := by
  unfold quarterMark markScore coreMass coreCount
  rw [Finset.sum_boole]

private theorem fewCoreScore_zero (I : Instance) : ∑ i, fewCoreScore I i = 0 := by
  unfold fewCoreScore quarterRaw
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,quarterMark_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  change (4/3:ℝ)*volume I-coreMass I-(I.n:ℝ)*(((4/3:ℝ)*volume I-coreMass I)/(I.n:ℝ)) = 0
  have hn : (I.n:ℝ) ≠ 0 := by exact_mod_cast I.n_pos.ne'
  field_simp [hn]
  ring

private theorem prefix_linear (I : Instance) (π : Order I) (k : ℕ) (hk : k ≤ I.n) :
    permPrefix (fewCoreScore I) k π = (4/3:ℝ)*permPrefix I.size k π-permPrefix (quarterMark I) k π-
      (k:ℝ)*(((4/3:ℝ)*volume I-coreMass I)/(I.n:ℝ)) := by
  induction k with
  | zero => simp [permPrefix]
  | succ k ih =>
    have h : k < I.n := Nat.lt_of_succ_le hk
    rw [permPrefix_step h,permPrefix_step h,permPrefix_step h,ih h.le]
    simp only [Nat.cast_succ,fewCoreScore,quarterRaw]
    ring

private theorem prefix_peak_ge {N : ℕ} (a : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (k : ℕ) (hk : k ≤ N) :
    |permPrefix a k π| ≤ permPrefixPeak a π :=
  Finset.le_sup' (fun i : Fin (N+1) => |permPrefix a i.val π|) (Finset.mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (N+1)))

/-- U5-S pathwise. At a filler opening every older box is already
heavy. All other steps increase the opening count no faster than the
core clock. This includes zero core, without dividing by core size. -/
theorem few_core_path (I : Instance) (π : Order I) (hsmall : (coreMass I:ℝ) ≤ (4/3:ℝ)*volume I) :
    (bins I π:ℝ) ≤ (4/3:ℝ)*volume I+1+permPrefixPeak (fewCoreScore I) π := by
  let Z := permPrefixPeak (fewCoreScore I) π
  let D := (4/3:ℝ)*volume I-coreMass I
  have hD : 0 ≤ D := sub_nonneg.mpr hsmall
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (prefix_peak_ge (fewCoreScore I) π 0 (Nat.zero_le _))
  have hbound (k : ℕ) (hk : k ≤ I.n) :
      (stateAfter I π k).length ≤ permPrefix (quarterMark I) k π+1+D+Z := by
    induction k with
    | zero =>
      simp only [stateAfter,word,List.take_zero,List.map_nil,runFrom,List.foldl_nil,List.length_nil,Nat.cast_zero,
        permPrefix,Nat.not_lt_zero,if_false,Finset.sum_const_zero,zero_add]
      linarith only [hD,hZ]
    | succ k ih =>
      let j : Label I := ⟨k,Nat.lt_of_succ_le hk⟩
      let s := stateAfter I π k
      let x := I.size (π j)
      have he := stateAfter_succ I π j
      change stateAfter I π (k+1) = step s x at he
      rw [he,permPrefix_step j.isLt]
      have hprev := ih j.isLt.le
      change (s.length:ℝ) ≤ _ at hprev
      cases hT : target s x with
      | some i =>
        simp only [step,hT,List.length_set]
        have hp : 0 ≤ quarterMark I (π j) := by unfold quarterMark markScore; split <;> norm_num
        change (s.length:ℝ) ≤ permPrefix (quarterMark I) k π+quarterMark I (π j)+1+D+Z
        linarith only [hprev,hp]
      | none =>
        simp only [step,hT,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
        change (s.length:ℝ)+1 ≤ permPrefix (quarterMark I) k π+quarterMark I (π j)+1+D+Z
        by_cases hcore : (1/4:ℝ) < x
        · have hp : quarterMark I (π j)=1 := if_pos hcore
          rw [hp]
          linarith only [hprev]
        · have hp : quarterMark I (π j)=0 := if_neg hcore
          rw [hp]
          have hs : ∀ z ∈ s, (3/4:ℝ) ≤ z := by
            intro y hy
            obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
            have H := (target_eq_none_iff s x).mp hT i
            linarith only [H,le_of_not_gt hcore]
          have hvol' := state_sum_big s (3/4:ℝ) hs
          have hvol : s.sum = permPrefix I.size k π := (prefix_invariant I π k).2.trans (prefix_score_sum I π _ k j.isLt.le).symm
          rw [hvol] at hvol'
          have hZ' := (le_abs_self (permPrefix (fewCoreScore I) k π)).trans (prefix_peak_ge (fewCoreScore I) π k j.isLt.le)
          rw [prefix_linear I π k j.isLt.le] at hZ'
          have ha : ((k:ℝ)/(I.n:ℝ))*D ≤ D := by
            have hn : 0 < (I.n:ℝ) := by exact_mod_cast I.n_pos
            exact (mul_le_mul_of_nonneg_right (div_le_one₀ hn |>.mpr (by exact_mod_cast j.isLt.le)) hD).trans_eq (one_mul _)
          have hZa : (4/3:ℝ)*permPrefix I.size k π-permPrefix (quarterMark I) k π ≤ D+Z := by
            change (4/3:ℝ)*permPrefix I.size k π-permPrefix (quarterMark I) k π- (k:ℝ)*(D/(I.n:ℝ)) ≤ Z at hZ'
            rw [show (k:ℝ)*(D/(I.n:ℝ)) = ((k:ℝ)/(I.n:ℝ))*D by ring] at hZ'
            linarith only [ha,hZ']
          linarith only [hvol',hZa]
  have hf := hbound I.n le_rfl
  have he : permPrefix (quarterMark I) I.n π = coreMass I := by
    unfold permPrefix
    simp only [Fin.isLt,if_true,Equiv.sum_comp,quarterMark_sum]
  rw [he] at hf
  have hb : (stateAfter I π I.n).length = bins I π := rfl
  rw [hb] at hf
  dsimp only [D] at hf
  linarith only [hf]

/-- Numerical energy in the few-core regime. The upper bound is finite
without a bound on the number of arbitrarily tiny fillers. -/
private theorem fewCore_energy (I : Instance) (hsmall : (coreMass I:ℝ) ≤ (4/3:ℝ)*volume I) :
    ∑ i, (fewCoreScore I i)^2 ≤ 4*volume I := by
  let D := (4/3:ℝ)*volume I-coreMass I
  let μ := D/(I.n:ℝ)
  have he : ∑ i, quarterRaw I i = D := by unfold quarterRaw; rw [Finset.sum_sub_distrib,← Finset.mul_sum,quarterMark_sum]; rfl
  have hn : (I.n:ℝ) ≠ 0 := by exact_mod_cast I.n_pos.ne'
  have hm : (I.n:ℝ)*μ = D := by dsimp [μ]; field_simp [hn]
  have hcenter : (∑ i, (fewCoreScore I i)^2) ≤ ∑ i, (quarterRaw I i)^2 := by
    have h (i : Label I) : (fewCoreScore I i)^2 = (quarterRaw I i)^2-2*μ*quarterRaw I i+μ^2 := by change (quarterRaw I i-μ)^2 = _; ring
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he]
    have h' := congrArg (fun x : ℝ => μ*x) hm
    change μ*((I.n:ℝ)*μ) = μ*D at h'
    have h'' : 0 ≤ μ*D := by exact mul_nonneg (div_nonneg (sub_nonneg.mpr hsmall) (by positivity)) (sub_nonneg.mpr hsmall)
    nlinarith only [h',h'']
  have hraw : (∑ i, (quarterRaw I i)^2) ≤ (16/9:ℝ)*volume I+coreMass I := by
    calc
      _ ≤ ∑ i : Label I, ((16/9:ℝ)*I.size i+quarterMark I i) := by
        apply Finset.sum_le_sum
        intro i _
        have hs := mul_le_mul_of_nonneg_left (I.size_le_one i) (I.size_pos i).le
        have hg : 0 ≤ quarterMark I i ∧ (quarterMark I i)^2=quarterMark I i := by
          unfold quarterMark markScore
          split <;> norm_num
        unfold quarterRaw
        nlinarith only [hs,hg.2,mul_nonneg (I.size_pos i).le hg.1]
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,quarterMark_sum]; rfl
  have hv : 0 ≤ volume I := Finset.sum_nonneg (fun i _ => (I.size_pos i).le)
  linarith only [hcenter,hraw,hsmall,hv]

theorem few_core_mean (I : Instance) (hsmall : (coreMass I:ℝ) ≤ (4/3:ℝ)*volume I) :
    expectedBins I ≤ (4/3:ℝ)*volume I+1+24*Real.sqrt (volume I) := by
  have h := permMean_mono I (fun π => few_core_path I π hsmall)
  have hm := perm_bridge_max (fewCoreScore I) (fewCoreScore_zero I)
  rw [uniform_average_mean] at hm
  change permMean I (permPrefixPeak (fewCoreScore I)) ≤ _ at hm
  have hs := Real.sqrt_le_sqrt (fewCore_energy I hsmall)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hs
  have hs3 : Real.sqrt 3 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (show (3:ℝ) ≤ 4 by norm_num)
    rwa [show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h
  have hZ := hm.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 6*Real.sqrt 3))
  have hZ' := hZ.trans (show 6*Real.sqrt 3*(2*Real.sqrt (volume I)) ≤ 24*Real.sqrt (volume I) by
    nlinarith only [mul_le_mul_of_nonneg_right hs3 (Real.sqrt_nonneg (volume I))])
  unfold expectedBins
  have hmean : (permMean I fun π => (4/3:ℝ)*volume I+1+permPrefixPeak (fewCoreScore I) π) =
      (4/3:ℝ)*volume I+1+permMean I (permPrefixPeak (fewCoreScore I)) := by
    have hc := permMean_const I ((4/3:ℝ)*volume I+1)
    unfold permMean at hc ⊢
    rw [Finset.sum_add_distrib,add_div,hc]
  rw [hmean] at h
  linarith only [h,hZ']

end
end BFAsymptotic
