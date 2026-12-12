import BFAsymptotic.ThresholdCoreBlockMean
import BFAsymptotic.ThresholdSuffixAssembly

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section
namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

def fullCount (h : ℕ) := N I t ρ/h

theorem full_end {h j : ℕ} (hj : j < fullCount I t ρ h) : (j+1)*h ≤ N I t ρ :=
  (Nat.mul_le_mul_right h hj).trans (Nat.div_mul_le_self _ _)

def fullSlots (h j : ℕ) := interval I t ρ (j*h) ((j+1)*h)

def fullCost (h : ℕ) (hp : 0 < h) (δ : ℝ) (j : ℕ) (π : CoreOrd I t ρ) : ℝ :=
  if hj : j < fullCount I t ρ h then
    realCost I t ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I t ρ hj) δ π
  else 0

def fullError (h : ℕ) (δ : ℝ) (j : ℕ) (π : CoreOrd I t ρ) : ℝ :=
  272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*(δ+2*residualCDFError I t ρ (coreSize I t ρ) (j*h) π)

private theorem mask_before_eq {n : ℕ} (a : ℕ) (π σ : Equiv.Perm (Fin n))
    (he : markedBlockMask (Finset.univ.filter (fun i : Fin n => a ≤ i.val)) (fun _ => True) π =
      markedBlockMask (Finset.univ.filter (fun i : Fin n => a ≤ i.val)) (fun _ => True) σ)
    (i : Fin n) (hi : i.val < a) : π i = σ i := by
  have hh := congrFun he i
  have hn : i ∉ Finset.univ.filter (fun i : Fin n => a ≤ i.val) := by simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_le]; exact hi
  simpa only [markedBlockMask,hn,false_and,if_false,Option.some.injEq] using hh

private theorem headKey_known {h i j : ℕ} (hij : i ≤ j) {π σ : CoreOrd I t ρ}
    (he : headKey I t ρ (j*h) π = headKey I t ρ (j*h) σ) : headKey I t ρ (i*h) π = headKey I t ρ (i*h) σ := by
  funext k
  unfold headKey markedBlockMask
  by_cases hk : k.val < i*h
  · have h' := mask_before_eq (j*h) π σ he k (hk.trans_le (Nat.mul_le_mul_right h hij))
    rw [h']
  · have h' : k ∈ future I t ρ (i*h) ∧ True := ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_not_gt hk⟩,trivial⟩
    rw [if_pos h',if_pos h']

/-- Real substitute costs and the offline sampled labels are both known
at the end of the block, including the trailing physical filler gap. -/
theorem fullCost_known (h : ℕ) (hp : 0 < h) (δ : ℝ) (j : ℕ) (π σ : CoreOrd I t ρ)
    (he : headKey I t ρ ((j+1)*h) π = headKey I t ρ ((j+1)*h) σ) :
    fullCost I t ρ h hp δ j π = fullCost I t ρ h hp δ j σ ∧
      (fullSlots I t ρ h j).map π.toEmbedding = (fullSlots I t ρ h j).map σ.toEmbedding := by
  have hknown (i : Fin (N I t ρ)) (hi : i.val < (j+1)*h) : π i = σ i := mask_before_eq _ _ _ he i hi
  constructor
  · unfold fullCost
    split
    · exact cost_eq_from_prefix I t ρ _ _ _ _ δ π σ hknown
    · rfl
  · ext a
    simp only [Finset.mem_map]
    constructor <;> rintro ⟨i,hi,he⟩
    · exact ⟨i,hi,(hknown i (Finset.mem_filter.mp hi).2).symm.trans he⟩
    · exact ⟨i,hi,(hknown i (Finset.mem_filter.mp hi).2).trans he⟩

private theorem fullCost_range (h : ℕ) (hp : 0 < h) (δ : ℝ) (hd : 0 < δ) (ht : 0 < t)
    (j : ℕ) (hj : j < fullCount I t ρ h) (π : CoreOrd I t ρ) :
    0 ≤ fullCost I t ρ h hp δ j π ∧ fullCost I t ρ h hp δ j π ≤ h := by
  let ref := (coreOrder I t ρ).symm π
  let W := blockWindow I t ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I t ρ hj) ref
  have hW := W.alternative_range δ hd ht (stateAfter I ref.val (cut I t ρ (j*h))) (⟨ref.val,fun _ _ => rfl⟩ : HeadFiber I (remainingSites I t ρ (j*h)) ref.val)
  have hc : W.ordinary.card = h := by
    change (intervalSites I t ρ (j*h) ((j+1)*h)).card = h
    rw [intervalSites,Finset.card_map,interval_card I t ρ (Nat.mul_le_mul_right h (Nat.le_succ j)) (full_end I t ρ hj),Nat.succ_mul]
    omega
  rw [hc] at hW
  have hj' : j < fullCount I t ρ h := hj
  simpa only [fullCost,dif_pos hj'] using hW

private theorem budget_le_card (J : Instance) (S : Finset (Label J)) : restrictedCost J S ≤ S.card := by
  let f (i : Label J) := if hi : i ∈ S then some (S.equivFin ⟨i,hi⟩) else none
  apply (restricted_cost_spec J S).2
  refine ⟨f,fun i => by by_cases hi : i∈S <;> simp [f,hi],fun j => ?_⟩
  let i := S.equivFin.symm j
  have he : Finset.univ.filter (fun a => f a = some j) = {i.val} := by
    ext a
    by_cases ha : a ∈ S
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,dif_pos ha,Option.some.injEq,Finset.mem_singleton]
      refine ⟨fun h => congrArg Subtype.val ((Equiv.apply_eq_iff_eq_symm_apply S.equivFin).mp h),fun h => ?_⟩
      have h' : (⟨a,ha⟩ : ↥S) = i := Subtype.ext h
      rw [h',Equiv.apply_symm_apply]
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,dif_neg ha,Finset.mem_singleton,reduceCtorEq]
      exact ⟨False.elim,fun h => ha (h.symm ▸ i.property)⟩
  rw [he,Finset.sum_singleton,Finset.sum_singleton]
  exact ⟨J.size_le_one _,by unfold countWeight; split <;> decide⟩

set_option maxHeartbeats 1900000 in
/-- Uniform suffix control for the actual replacement costs of a
physical core calendar. The cut can be chosen after all placements.
Every probability and local bias hypothesis is supplied internally. -/
theorem all_suffix_cost (hn : 0 < N I t ρ) (h : ℕ) (hp : 0 < h) (δ : ℝ) (hd : 0 < δ) (ht : 0 < t)
    (select : CoreOrd I t ρ → ℕ) (hc : ∀ π, select π ≤ fullCount I t ρ h) :
    let J := coreInst I t ρ hn
    let q := fullCount I t ρ h
    let share := (h:ℝ)*restrictedCost J Finset.univ/J.n
    permMean J (fun π => suffixSum (fullCost I t ρ h hp δ) q (select π) π) ≤
      permMean J (fun π => (13/10:ℝ)*((q-select π:ℕ):ℝ)*share)+
      (13/10:ℝ)*(q:ℝ)*12*(1+(h:ℝ)^(2/3:ℝ))+
      (q:ℝ)*(272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*δ)+72*Real.sqrt (N I t ρ:ℝ)+6*Real.sqrt (1+4*(q:ℝ)*(2*h)^2) := by
  dsimp only
  let J := coreInst I t ρ hn
  let q := fullCount I t ρ h
  let Y := fullCost I t ρ h hp δ
  let err := fullError I t ρ h δ
  let R := fullSlots I t ρ h
  let key (j : ℕ) := headKey I t ρ (j*h)
  have hsize (j : ℕ) (hj : j < q) : (R j).card=h := by
    unfold R fullSlots
    rw [interval_card I t ρ (Nat.mul_le_mul_right h (Nat.le_succ j)) (full_end I t ρ hj),Nat.succ_mul]
    omega
  have hnon (π : Order J) (j : ℕ) (_ : j < q) : 0 ≤ err j π := by
    have h := residualCDFError_nonneg I t ρ (coreSize I t ρ) (j*h) π
    dsimp [err,fullError]
    positivity
  have hknown : ∀ ⦃j π σ⦄, key (j+1) π = key (j+1) σ →
      Y j π-(13/10:ℝ)*restrictedCost J ((R j).map π.toEmbedding) = Y j σ-(13/10:ℝ)*restrictedCost J ((R j).map σ.toEmbedding) := by
    intro j π σ he
    obtain ⟨hy,hr⟩ := fullCost_known I t ρ h hp δ j π σ he
    rw [show Y j π = Y j σ from hy,show (R j).map π.toEmbedding = (R j).map σ.toEmbedding from hr]
  have hbound (j : ℕ) (hj : j < q) (π : Order J) : |Y j π-(13/10:ℝ)*restrictedCost J ((R j).map π.toEmbedding)| ≤ 2*(h:ℝ) := by
    obtain ⟨h₀,h₁⟩ := fullCost_range I t ρ h hp δ hd ht j hj π
    have hc' := budget_le_card J ((R j).map π.toEmbedding)
    rw [Finset.card_map,hsize j hj] at hc'
    have hcR : ((restrictedCost J ((R j).map π.toEmbedding)):ℝ) ≤ h := by exact_mod_cast hc'
    have hnR : 0 ≤ (restrictedCost J ((R j).map π.toEmbedding):ℝ) := by positivity
    exact abs_le.mpr ⟨by dsimp [Y] at *; linarith only [h₀,hcR,Nat.cast_nonneg (α:=ℝ) h],by dsimp [Y] at *; linarith only [h₁,hnR,Nat.cast_nonneg (α:=ℝ) h]⟩
  have hbias (j : ℕ) (hj : j < q) (π : Order J) :
      fiberMean (key j) (fun σ => Y j σ-(13/10:ℝ)*restrictedCost J ((R j).map σ.toEmbedding)) (key j π) ≤ err j π := by
    have hb := core_head_bias I t ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I t ρ hj) δ hd ht ((coreOrder I t ρ).symm π)
    dsimp only at hb
    simp only [Equiv.apply_symm_apply] at hb
    have hsub : (j+1)*h-j*h=h := by rw [Nat.add_mul,one_mul]; omega
    rw [hsub] at hb
    have hj' : j < fullCount I t ρ h := hj
    have he : (fun σ : Order J => Y j σ-(13/10:ℝ)*restrictedCost J ((R j).map σ.toEmbedding)) =
        (fun σ => realCost I t ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I t ρ hj) δ σ-
          (13/10:ℝ)*restrictedCost J ((R j).map σ.toEmbedding)) :=
      funext (fun σ => by simp only [Y,fullCost,dif_pos hj'])
    exact (congrArg (fun f => fiberMean (key j) f (key j π)) he).le.trans hb
  have hh := sampled_suffix_budget J q h hp R hsize key Y err (2*(h:ℝ)) (by intro i j π σ hij he; exact headKey_known I t ρ hij he) select hc hknown hbound hbias hnon
  let e0 := 272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*δ
  have hErr (i : ℕ) (hi : i ∈ Finset.range q) : permMean J (err i) ≤ e0+36*((h:ℝ)/Real.sqrt ((N I t ρ:ℝ)-i*h)) := by
    have hi' := Finset.mem_range.mp hi
    have hle := full_end I t ρ hi'
    have hlt : i*h < N I t ρ := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) hp).trans_le hle
    have he := residualCDFError_mean I t ρ (i*h) hlt
    let d := residualCDFError I t ρ (coreSize I t ρ) (i*h)
    have hx : err i = fun π => e0+4*(h:ℝ)*d π := by funext π; dsimp [err,fullError,e0,d]; ring
    rw [hx]
    have hr : (∑ π : Order J, (e0+4*(h:ℝ)*d π)) / (Fintype.card (Order J):ℝ) = e0+4*(h:ℝ)*mean d := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mul_div_cancel_left₀ _ (BFShared.perm_card_pos J).ne']
      rfl
    unfold permMean
    rw [hr]
    have H := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(h:ℝ) by positivity)
    change 4*(h:ℝ)*mean d ≤ 4*(h:ℝ)*(9/Real.sqrt ((N I t ρ:ℝ)-(i*h:ℕ))) at H
    push_cast at H
    calc
      _ ≤ e0+4*(h:ℝ)*(9/Real.sqrt ((N I t ρ:ℝ)-(i:ℝ)*h)) := add_le_add_left H _
      _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.range q) hErr
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at hs
  have hsum : (∑ i ∈ Finset.range q, (h:ℝ)/Real.sqrt ((N I t ρ:ℝ)-i*h)) ≤ 2*Real.sqrt (N I t ρ:ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (h:ℝ)/Real.sqrt ((N I t ρ:ℝ)-i*h)) q]
    exact residual_sqrt_calendar _ h q hp (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  dsimp only at hh
  linarith only [hh,hs,hsum]

end CoreCalendar
end
end BFAsymptotic
