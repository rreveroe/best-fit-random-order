import BFAsymptotic.ThresholdFinalCut

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

def quarterCoreLabels (I : Instance) : Finset (Label I) := Finset.univ.filter (fun i => (1/4:ℝ) < I.size i)

def cutError (N h : ℕ) (δ : ℝ) : ℝ :=
  let q := N/h
  (13/10:ℝ)*(q:ℝ)*12*(1+(h:ℝ)^(2/3:ℝ))+
    (q:ℝ)*(272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*δ)+72*Real.sqrt (N:ℝ)+6*Real.sqrt (1+4*(q:ℝ)*(2*(h:ℝ))^2)+
    (1+1/δ)*(9*(h:ℝ)+3)+2+4*(h:ℝ)

def peakPrice (δ : ℝ) : ℝ := 16*(1+1/δ)+28/3

private theorem permMean_add {J : Instance} (f g : Order J → ℝ) :
    permMean J (fun π => f π+g π) = permMean J f+permMean J g := by
  unfold permMean
  rw [Finset.sum_add_distrib,add_div]

private theorem permMean_sub {J : Instance} (f g : Order J → ℝ) :
    permMean J (fun π => f π-g π) = permMean J f-permMean J g := by
  unfold permMean
  rw [Finset.sum_sub_distrib,sub_div]

private theorem permMean_scale {J : Instance} (c : ℝ) (f : Order J → ℝ) :
    permMean J (fun π => c*f π) = c*permMean J f := by
  unfold permMean
  rw [← Finset.mul_sum,mul_div_assoc]

namespace CoreCalendar
local notation "τ" => (1/4:ℝ)
variable (I : Instance) (ρ : Order I)

theorem core_stock_identity : (Finset.univ : Finset (Fin (N I τ ρ))).map (stock I τ ρ) = quarterCoreLabels I := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,core_stock_size I τ ρ j⟩
  · intro hi
    have he : ρ.symm i ∈ coreSites I τ ρ := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hi).2
    let a := ((coreSites I τ ρ).orderIsoOfFin rfl).symm ⟨ρ.symm i,he⟩
    have ha : ((coreSites I τ ρ).orderIsoOfFin rfl a).val = ρ.symm i :=
      congrArg Subtype.val (((coreSites I τ ρ).orderIsoOfFin rfl).toEquiv.apply_symm_apply ⟨ρ.symm i,he⟩)
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,(congrArg ρ ha).trans (ρ.apply_symm_apply i)⟩

theorem core_budget_le_opt (hn : 0 < N I τ ρ) : restrictedCost (coreInst I τ ρ hn) Finset.univ ≤ opt I := by
  change restrictedCost (substockInstance I hn (stock I τ ρ)) Finset.univ ≤ opt I
  rw [restrictedCost_map_exact,core_stock_identity]
  exact quarter_core_restricted_cost_le_opt I _ (fun i hi => (Finset.mem_filter.mp hi).2)

set_option maxHeartbeats 1500000 in
/-- On one real filler fiber, average the two complementary shares of
one realized cut. The residual physical-volume peak is deliberately
left inside this mean until returning to the full permutation law. -/
theorem complement_fiber_mean (hn : 0 < N I τ ρ) (h : ℕ) (hp : 0 < h) (δ : ℝ) (hd : 0 < δ)
    (hV : volume I/(N I τ ρ:ℝ) ≤ 1) :
    mean (fun π : QuarterFiber I ρ => (bins I π.val:ℝ)-peakPrice δ*volPeak I τ ρ π) ≤
      (4/3:ℝ)*opt I+cutError (N I τ ρ) h δ := by
  let e := coreOrder I τ ρ
  let J := coreInst I τ ρ hn
  let select (σ : Order J) := finalCut I ρ h hp δ (e.symm σ)
  let z (σ : Order J) := volPeak I τ ρ (e.symm σ)
  let q := fullCount I τ ρ h
  let Y (σ : Order J) := suffixSum (fullCost I τ ρ h hp δ) q (select σ) σ
  let V (σ : Order J) := (4/3:ℝ)*(volume I/(N I τ ρ:ℝ)*((select σ*h:ℕ):ℝ))
  let tailBudget (σ : Order J) := (13/10:ℝ)*((q-select σ:ℕ):ℝ)*((h:ℝ)*restrictedCost J Finset.univ/J.n)
  let A := (1+1/δ)*(9*(h:ℝ)+3)+2+4*(h:ℝ)
  have hsel (σ : Order J) : select σ ≤ q := finalCut_le I ρ h hp δ (e.symm σ)
  have hV' (σ : Order J) : V σ+tailBudget σ ≤ (4/3:ℝ)*opt I := by
    let B := (4/3:ℝ)*opt I
    let b := select σ
    let u := ((b*h:ℕ):ℝ)/(N I τ ρ:ℝ)
    let v := (((q-b)*h:ℕ):ℝ)/(N I τ ρ:ℝ)
    have hb : b≤q := hsel σ
    have hN : (0:ℝ) < N I τ ρ := by exact_mod_cast hn
    have hfrac : u+v ≤ 1 := by
      have hd : b*h+(q-b)*h=q*h := by rw [← Nat.add_mul,Nat.add_sub_of_le hb]
      have hc : (q*h:ℕ) ≤ N I τ ρ := Nat.div_mul_le_self _ _
      dsimp [u,v]
      rw [← add_div,← Nat.cast_add,hd]
      exact (div_le_one₀ hN).mpr (by exact_mod_cast hc)
    have hU : V σ ≤ B*u := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (volume_le_opt I) (show 0 ≤ (4/3:ℝ) by norm_num)) (show 0 ≤ u by dsimp [u]; positivity)
      calc
        _ = (4/3:ℝ)*volume I*u := by dsimp [V,u,b]; ring
        _ ≤ _ := H
    have hW : tailBudget σ ≤ B*v := by
      have hopt : (restrictedCost J Finset.univ:ℝ) ≤ opt I := by exact_mod_cast core_budget_le_opt I ρ hn
      have h' := mul_le_mul_of_nonneg_right (show (13/10:ℝ)*restrictedCost J Finset.univ ≤ B by
        dsimp [B]; linarith only [hopt,Nat.cast_nonneg (α:=ℝ) (opt I)]) (show 0 ≤ v by dsimp [v]; positivity)
      calc
        _ = (13/10:ℝ)*restrictedCost J Finset.univ*v := by dsimp [tailBudget,v,b,J,coreInst,substockInstance]; push_cast; ring
        _ ≤ _ := h'
    exact (add_le_add hU hW).trans (by rw [← mul_add]; exact (mul_le_mul_of_nonneg_left hfrac (by dsimp [B]; positivity)).trans_eq (mul_one _))
  have hpath (σ : Order J) : (bins I (e.symm σ).val:ℝ)-peakPrice δ*z σ ≤ V σ+Y σ+A := by
    have h' := complement_path I ρ h hp δ hd (e.symm σ) hn hV
    dsimp only at h'
    rw [Equiv.apply_symm_apply] at h'
    change _ ≤ V σ+Y σ+(1+1/δ)*(9*↑h+3+16*z σ)+2+4*↑h+(28/3)*z σ at h'
    dsimp only [peakPrice,A]
    nlinarith only [h']
  have hm := permMean_mono J hpath
  simp only [permMean_add,permMean_const] at hm
  have htail := all_suffix_cost I τ ρ hn h hp δ hd (by norm_num) select hsel
  dsimp only at htail
  change permMean J Y ≤ permMean J tailBudget + (13/10:ℝ)*(q:ℝ)*12*(1+(h:ℝ)^(2/3:ℝ))+
    (q:ℝ)*(272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*δ)+72*Real.sqrt (N I τ ρ:ℝ)+6*Real.sqrt (1+4*(q:ℝ)*(2*(h:ℝ))^2) at htail
  have hcomp := permMean_le J _ _ hV'
  rw [permMean_add] at hcomp
  have hmean : (mean fun π : QuarterFiber I ρ => (bins I π.val:ℝ)-peakPrice δ*volPeak I τ ρ π) =
      (permMean J fun σ => (bins I (e.symm σ).val:ℝ)-peakPrice δ*z σ) :=
    (mean_comp e.symm _).symm
  rw [hmean]
  dsimp only [cutError]
  dsimp only [A,q,fullCount] at hm htail ⊢
  linarith only [hm,htail,hcomp]

end CoreCalendar

open CoreCalendar

/-- Remove the fixed filler conditioning only after pricing the same
physical post-hoc cut on each path. The deviation peak is then averaged
on the entire original uniform labelled experiment. -/
theorem large_core_mean_unscaled (I : Instance) (h : ℕ) (hp : 0 < h) (δ : ℝ) (hd : 0 < δ)
    (hlarge : (4/3:ℝ)*volume I < (coreMass I:ℝ)) :
    expectedBins I ≤ (4/3:ℝ)*opt I+cutError (coreMass I) h δ+peakPrice δ*18*Real.sqrt (coreMass I:ℝ) := by
  let Z := permPrefixPeak (volumeBridgeScore I.size (1/4))
  let key (π : Order I) := markedBlockMask (Finset.univ : Finset (Label I)) (fun i => (1/4:ℝ) < I.size i) π
  let f (π : Order I) := (bins I π:ℝ)-peakPrice δ*Z π
  have hVp : 0 ≤ volume I := Finset.sum_nonneg (fun i _ => (I.size_pos i).le)
  have hn : (0:ℝ) < coreMass I := (mul_nonneg (by norm_num) hVp).trans_lt hlarge
  have hV : volume I/(coreMass I:ℝ) ≤ 1 := (div_le_one₀ hn).mpr (by linarith only [hVp,hlarge])
  have h : mean f ≤ (4/3:ℝ)*opt I+cutError (coreMass I) h δ := by
    apply mean_le_of_fiber_mean_le key
    intro k hk
    let ρ := (Classical.choice hk).val
    have he : key ρ = k := (Classical.choice hk).property
    rw [← he]
    have hc : freeBlockPositions Finset.univ (fun i => (1/4:ℝ) < I.size i) ρ = coreSites I (1/4) ρ := rfl
    let e : {π : Order I // key π = key ρ} ≃ CoreCalendar.QuarterFiber I ρ :=
      (marked_block_fiber Finset.univ (fun i => (1/4:ℝ) < I.size i) ρ).trans (Equiv.subtypeEquivRight (fun _ => by simp only [hc]))
    have hs : CoreCalendar.N I (1/4) ρ = coreMass I := count_positions_eq I (1/4) ρ
    have hp' : 0 < CoreCalendar.N I (1/4) ρ := by rw [hs]; exact_mod_cast hn
    have hV' : volume I/(CoreCalendar.N I (1/4) ρ:ℝ) ≤ 1 := by rw [hs]; exact hV
    have hM := complement_fiber_mean I ρ hp' h hp δ hd hV'
    rw [hs] at hM
    exact (mean_comp e (fun π => f π.val)).le.trans hM
  have hZ := volume_core_prefix_mean I.size (1/4) (fun i => ⟨(I.size_pos i).le,I.size_le_one i⟩) (by exact_mod_cast hn : 0 < coreCount I.size (1/4))
  rw [uniform_average_mean] at hZ
  have hc₁ : (1:ℝ) ≤ coreMass I := by exact_mod_cast (show 0 < coreMass I by exact_mod_cast hn)
  have hZ' : mean Z ≤ 18*Real.sqrt (coreMass I:ℝ) := by
    have he : volume I^2/(coreMass I:ℝ) ≤ coreMass I := by
      apply (div_le_iff₀ hn).mpr
      have hle : volume I ≤ coreMass I := by linarith only [hVp,hlarge]
      nlinarith only [mul_le_mul_of_nonneg_left hle hVp,mul_le_mul_of_nonneg_left hle hn.le]
    have hf : 1+2*(totalVolume I.size+(totalVolume I.size)^2/coreCount I.size (1/4)) ≤ 9*(coreMass I:ℝ) := by
      change 1+2*(volume I+volume I^2/(coreMass I:ℝ)) ≤ _
      linarith only [he,hVp,hlarge,hc₁]
    refine hZ.trans ?_
    have hh := Real.sqrt_le_sqrt hf
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9),show Real.sqrt (9:ℝ)=3 by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hh
    linarith only [hh]
  have hp' : 0 ≤ peakPrice δ := by unfold peakPrice; positivity
  change permMean I f ≤ _ at h
  change permMean I Z ≤ _ at hZ'
  dsimp only [f] at h
  rw [permMean_sub,permMean_scale] at h
  have hpay := mul_le_mul_of_nonneg_left hZ' hp'
  unfold expectedBins
  nlinarith only [h,hpay]

end
end BFAsymptotic
