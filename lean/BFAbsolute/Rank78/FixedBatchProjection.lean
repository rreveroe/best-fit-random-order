import BFAbsolute.Rank78.FixedBatchScale
import BFAbsolute.Rank78.RetainedPeakProjection
import BFAbsolute.Head.PeakConvex

namespace BFAbsolute.Rank78.FixedBatch
open BFShared BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

/-- The finite batch is embedded into the numbered support of `FeeSupport`.
Virtual labels have no inverse image in this embedding. -/
def physicalSlot {I : Instance} (f : Label I → Fin (opt I)) : Label I ↪ Fin (I.n+5*opt I) :=
  ⟨fun a => (retainedAugIndex f).symm (realLift f a),
    (retainedAugIndex f).symm.injective.comp (realLift_injective f)⟩

def numberedBatch {I : Instance} (j : Fin (markedLabels I).card) (f : Label I → Fin (opt I)) :
    Finset (Fin (I.n+5*opt I)) := (batch I j).map (physicalSlot f)

@[simp] theorem numberedBatch_card {I : Instance} (j : Fin (markedLabels I).card) (f : Label I → Fin (opt I)) :
    (numberedBatch j f).card = j.val+1 := by simp [numberedBatch]

private theorem sum_phys_prefix {I : Instance} (π : Order I) {t : ℕ} (ht : t ≤ I.n) (g : Label I → ℝ) :
    (∑ a : Label I, if (π.symm a).val < t then g a else 0) = ∑ j ∈ Cut.positions I t, g (π j) := by
  rw [sum_prefix_selector π ht g]
  unfold Cut.positions
  rw [Finset.sum_filter]
  simpa only [Equiv.refl_symm,Equiv.refl_apply] using
    (sum_prefix_selector (Equiv.refl (Label I)) ht (fun a => g (π a))).symm

private theorem sum_numbered_bonus {I : Instance} (j : Fin (markedLabels I).card) (f : Label I → Fin (opt I))
    (σ : Equiv.Perm (Fin (I.n+5*opt I))) {u t : ℕ} (ht : t ≤ I.n)
    (hs : ∀ a : Label I, ((σ.symm (physicalSlot f a)).val < u ↔ ((realOrder σ).symm a).val < t)) :
    (∑ i : Fin (I.n+5*opt I), if (σ.symm i).val < u then
        (if i ∈ numberedBatch j f then (3:ℝ) else 0) else 0) =
      3 * ((arrivals I (realOrder σ) (batch I j) t).card : ℝ) := by
  classical
  let A := batch I j
  let U := numberedBatch j f
  let g (a : Label I) : ℝ := if a ∈ A then 3 else 0
  have e (i : Fin (I.n+5*opt I)) :
      (if (σ.symm i).val < u then (if i ∈ U then (3:ℝ) else 0) else 0) =
      (if i ∈ U then (if (σ.symm i).val < u then (3:ℝ) else 0) else 0) := by
    by_cases h : i ∈ U <;> by_cases h' : (σ.symm i).val < u <;> simp [h,h']
  have hphys := sum_phys_prefix (realOrder σ) ht g
  have hchange (a : Label I) : (if ((realOrder σ).symm a).val < t then g a else 0) =
      (if a ∈ A then (if ((realOrder σ).symm a).val < t then (3:ℝ) else 0) else 0) := by
    by_cases h : a ∈ A <;> by_cases h' : ((realOrder σ).symm a).val < t <;> simp [g,h,h']
  simp only [hchange] at hphys
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hphys
  change (∑ i, if (σ.symm i).val < u then (if i ∈ U then (3:ℝ) else 0) else 0) = _
  simp only [e]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change (∑ i ∈ (batch I j).map (physicalSlot f), if (σ.symm i).val < u then (3:ℝ) else 0) = _
  rw [Finset.sum_map]
  simp only [hs]
  rw [hphys]
  simp only [g, A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, arrivals]

/-- Same augmented prefix pays the fee, all marks already seen, and the
physical deficit. It is valid for every augmented order, before averaging. -/
theorem augmented_bill {I : Instance} (j : Fin (markedLabels I).card) {f : Label I → Fin (opt I)}
    (W : FeeSupport I j f) (σ : Equiv.Perm (Fin (I.n+5*opt I))) :
    let C := 5+exceptionFee (I.size (markedRank I j).val)
    let w := W.weight ∘ retainedAugIndex f
    let A := numberedBatch j f
    ∃ S : Finset (Fin (I.n+5*opt I)),
      (∀ w' : Fin (I.n+5*opt I) → ℝ, (∑ i ∈ S, w' i) ≤ Head.permPeak w' σ) ∧
      (Z I (realOrder σ) : ℝ)+3*A.card ≤ C+∑ i ∈ S, (w i+if i ∈ A then (3:ℝ) else 0) := by
  classical
  let π := realOrder σ
  let e := retainedAugIndex f
  let A := numberedBatch j f
  let x := I.size (markedRank I j).val
  obtain ⟨t,ht,hcut⟩ := cut_bill_fixed_fee I π (batch_marked I j) (rank_label_marked I j)
    (fun _ ha => batch_size_le ha)
  obtain ⟨u,hu,hselect⟩ := projected_prefix_selector f σ ht
  let S := (Finset.univ : Finset (Fin (I.n+5*opt I))).filter (fun i => (σ.symm i).val < u)
  refine ⟨S,fun w' => ?_,?_⟩
  · change _ ≤ peak (wordStep (fun i => w' (σ i))) (I.n+5*opt I)
    have h := height_le_peak (wordStep (fun i => w' (σ i))) hu
    rw [height_wordStep_eq_sum_cast _ hu, ← sum_prefix_selector σ hu w', ← Finset.sum_filter] at h
    exact h
  · let sel (a : AugLabel f) : Bool := decide (((σ.trans e).symm a).val < u)
    have hd := W.prefix_le sel
    have he (a : Label I) : sel (realLift f a) = true ↔ (π.symm a).val < t := by
      simpa only [sel,e,π,decide_eq_true_eq] using hselect a
    simp only [he] at hd
    rw [sum_phys_prefix π ht (fun a => rawFeeWeight x (I.size a))] at hd
    have hw : (∑ i, if sel i then W.weight i else 0) = ∑ i ∈ S, W.weight (e i) := by
      rw [← Equiv.sum_comp e (fun i => if sel i then W.weight i else 0), Finset.sum_filter]
      change (∑ i, if decide ((σ.symm (e.symm (e i))).val < u) = true then W.weight (e i) else 0) = _
      simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
    rw [hw] at hd
    have eFee : (∑ a ∈ Cut.positions I t, rawFeeWeight x (I.size (π a))) - 3*D I =
        X I π t + (∑ a ∈ Cut.positions I t, fee x (I.size (π a))) := by
      simp only [rawFeeWeight,baseFeeWeight,X,prefixScore,Finset.sum_add_distrib]
      ring
    rw [eFee] at hd
    have hBonus := sum_numbered_bonus j f σ ht (fun a => hselect a)
    rw [← Finset.sum_filter] at hBonus
    change (∑ i ∈ S, if i ∈ A then (3:ℝ) else 0) = _ at hBonus
    rw [show A.card = (batch I j).card by simp [A,numberedBatch]]
    simp only [Finset.sum_add_distrib,Function.comp_apply]
    linarith only [hcut,hd,hBonus]

end
end BFAbsolute.Rank78.FixedBatch
