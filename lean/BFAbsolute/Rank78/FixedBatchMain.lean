import BFAbsolute.Rank78.FixedBatchFar
import BFAbsolute.Rank78.FixedBatchMargins
import BFAbsolute.Rank78.FixedBatchMajor
import BFAbsolute.Rank78.FixedBatchProjection

namespace BFAbsolute.Rank78.FixedBatch
open BFShared BFAbsolute.Head BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

private theorem sum_subset_le_positive {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, w i) ≤ ∑ i, max 0 (w i) :=
  (Finset.sum_le_sum fun i _ => le_max_right 0 (w i)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => le_max_left 0 (w i)))

private theorem sum_subset_le_tail {n : ℕ} (w : Fin n → ℝ) (T : ℝ) (S : Finset (Fin n))
    (hlo : ∀ i, -2 ≤ w i) (ht : ∑ i,w i ≤ T) :
    (∑ i ∈ S, w i) ≤ T+2*((n:ℝ)-S.card) := by
  classical
  have h := Finset.sum_le_sum (s := Sᶜ) (fun i _ => hlo i)
  have hc : (Sᶜ.card : ℝ) = (n:ℝ)-S.card := by
    rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using S.card_le_univ)]
  simp only [Finset.sum_const,nsmul_eq_mul,hc] at h
  have hf := Finset.sum_add_sum_compl S w
  linarith only [h,hf,ht]

/-- All stochastic reasoning in the new near branch is handled by one
labelled uniform projection and one symmetric convex peak comparison.
The only numerical premises are the two fixed tables. -/
theorem ratio_near_of_two_peaks (I : Instance) (hk : 78 ≤ opt I) (hd : 41*D I < 2*opt I)
    (hSmall : peakFunctional id (fixedBatchSmall 177 0) ≤ 801/25)
    (hHigh : peakFunctional id (fixedBatchHigh 176) ≤ 26) : ratio I ≤ (29999/20000:ℝ) := by
  classical
  let k := opt I
  let j := lastRank I hk hd
  let x := I.size (markedRank I j).val
  let C := 5+exceptionFee x
  let s := (78:ℝ)/k
  let β := (39:ℝ)/batchSize k
  let n := I.n+5*k
  have hj : j.val = batchSize k-1 := rfl
  have hjk : j.val ≤ k := by rw [hj]; unfold batchSize; omega
  obtain ⟨f,⟨W⟩⟩ := exists_feeSupport I j hjk
  let e := retainedAugIndex f
  let w : Fin n → ℝ := W.weight ∘ e
  let A := numberedBatch j f
  let u := scaledWeight s β w A
  have hc : A.card = batchSize k := by
    rw [show A = numberedBatch j f from rfl, numberedBatch_card, hj]
    have h : 0 < batchSize k := batchSize_pos hk
    omega
  obtain ⟨hs,hs1,hsk,hβ,hβJ,hbs,hsJ,hβ3⟩ := scale_coefficients hk
  have hβA : β*A.card = 39 := by rw [hc]; exact hβJ
  have hsA : 13 ≤ s*A.card := by rw [hc]; exact hsJ
  have hmean : s*permMean I (fun π => (Z I π : ℝ)) ≤ s*C-39+peakFunctional id u := by
    have hpoint (σ : Equiv.Perm (Fin n)) : s*(Z I (realOrder σ) : ℝ) ≤ s*C-39+permPeak u σ := by
      obtain ⟨S,hpeak,hcut⟩ := augmented_bill j W σ
      have hbig := mul_le_mul_of_nonneg_left hcut hs.le
      have hpre := subset_scaled_bonus s β w A S hbs hβA
      have hP := hpeak u
      change s*((Z I (realOrder σ) : ℝ)+3*A.card) ≤ s*(C+(∑ i ∈ S, (w i+(if i ∈ A then (3:ℝ) else 0)))) at hbig
      nlinarith only [hbig,hpre,hP]
    have h := Finset.expect_le_expect (s := Finset.univ) (fun σ _ => hpoint σ)
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      realOrder_uniform I.n (5 * opt I) (fun π => (Z I π : ℝ))] at h
    rw [permMean_eq_expect]
    exact h
  have hwbox (i : Fin n) : -2 ≤ w i ∧ w i ≤ 2 := W.box (e i)
  have hwpos : (∑ i, max 0 (w i)) ≤ 2*(k:ℝ) := by
    change (∑ i, max 0 (W.weight (e i))) ≤ _
    rw [Equiv.sum_comp e (fun a => max 0 (W.weight a))]
    simpa only [Prefix.posPart,max_comm] using W.positive
  have hwt : (∑ i, w i) ≤ -(k:ℝ)+feeAllowance (feeMode x) k j.val (D I) := by
    change (∑ i, W.weight (e i)) ≤ _
    rw [Equiv.sum_comp e W.weight]
    exact W.total
  obtain ⟨hlo,hpos,htot⟩ := scaledWeight_profile s β _ w A hs.le hs1 hsk hβ hβA
    (fun i => (hwbox i).1) hwpos hwt
  have hn : 177 ≤ n := by dsimp [n,k]; omega
  have hwA (i : Fin n) (hi : i ∈ A) : w i ≤ 1 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    change W.weight (e ((retainedAugIndex f).symm (realLift f a))) ≤ 1
    rw [Equiv.apply_symm_apply]
    exact batch_weight_le_one W ha
  apply ratio_of_scaled_mean_Z I hk
  by_cases hsmallMode : feeMode x = .small
  · have hwA' (i : Fin n) (hi : i ∈ A) : w i ≤ 0 := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
      change W.weight (e ((retainedAugIndex f).symm (realLift f a))) ≤ 0
      rw [Equiv.apply_symm_apply]
      exact batch_weight_small W hsmallMode ha
    let ε := smallBump k (D I)
    have hε : 0 ≤ ε := le_max_left _ _
    have htotal : (∑ i,u i) ≤ 23+ε := by
      rw [hsmallMode,hj] at htot
      exact htot.trans (small_scaled_total hk)
    have hS (S : Finset (Fin n)) := scaledWeight_subset_upper s β 0 w A S hs.le hs1 hβ3 hβA hsA
      (by norm_num) (by norm_num) (fun i => (hwbox i).2) hwA'
    have hmaj := fixedBatchSmall_weakMajor hn hε
      (fun S => by simpa using (hS S).1) (fun S => by simpa using (hS S).2)
      (fun S => (sum_subset_le_positive u S).trans hpos) (fun S => sum_subset_le_tail u _ S hlo htotal)
    have hP := fixedBatchSmall_peak_le hn hε hmaj
    have hC : s*C = (494:ℝ)/k := by dsimp only [s,C,exceptionFee]; rw [hsmallMode]; ring
    have hbudget := small_charge_and_bump hk hd
    linarith only [hmean,hP,hSmall,hC,hbudget]
  · have htotal : (∑ i,u i) ≤ 14 := by
      cases hm : feeMode x with
      | small => exact (hsmallMode hm).elim
      | middle => rw [hm,hj] at htot; exact htot.trans (middle_scaled_total hk hd)
      | large => rw [hm,hj] at htot; exact htot.trans (large_scaled_total hk hd)
    have hS (S : Finset (Fin n)) := scaledWeight_subset_upper s β 1 w A S hs.le hs1 hβ3 hβA hsA
      (by norm_num) (by norm_num) (fun i => (hwbox i).2) hwA
    have hn' : 176 ≤ n := by omega
    have hmaj := fixedBatchHigh_weakMajor hn'
      (fun S => by simpa only [show (1:ℝ)+3 = 4 by norm_num] using (hS S).1)
      (fun S => by simpa only [show (13:ℝ)*(1+1) = 26 by norm_num] using (hS S).2)
      (fun S => (sum_subset_le_positive u S).trans (hpos.trans (by norm_num)))
      (fun S => sum_subset_le_tail u _ S hlo htotal)
    have hP := fixedBatchHigh_peak_le hn' hmaj
    have hC : C ≤ 9 := by dsimp only [C,exceptionFee]; split <;> norm_num
    have hsC : s*C ≤ 9 := (mul_le_mul_of_nonneg_left hC hs.le).trans (by linarith only [hs1])
    linarith only [hmean,hP,hHigh,hsC]

/-- Actual instance statement, with no assumption on the monotonicity of `Up`. -/
theorem ratio_from_78_of_two_peaks (I : Instance) (hk : 78 ≤ opt I)
    (hSmall : peakFunctional id (fixedBatchSmall 177 0) ≤ 801/25)
    (hHigh : peakFunctional id (fixedBatchHigh 176) ≤ 26) : ratio I ≤ (29999/20000:ℝ) := by
  by_cases hD : 2*opt I ≤ 41*D I
  · exact ratio_far I hk hD
  · exact ratio_near_of_two_peaks I hk (lt_of_not_ge hD) hSmall hHigh

end
end BFAbsolute.Rank78.FixedBatch
