import BFAsymptotic.ThresholdCoreCDF
import BFAsymptotic.ThresholdBlockPathCost
import BFAsymptotic.ThresholdSubstockCost

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section
namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

abbrev CoreOrd := Equiv.Perm (Fin (N I t ρ))

def coreInst (hp : 0 < N I t ρ) : Instance := substockInstance I hp (stock I t ρ)

def physicalOrder (π : CoreOrd I t ρ) : Order I := ((coreOrder I t ρ).symm π).val

theorem physicalOrder_at (π : CoreOrd I t ρ) (i : Fin (N I t ρ)) :
    physicalOrder I t ρ π (site I t ρ i) = stock I t ρ (π i) := by
  have h := report I t ρ ((coreOrder I t ρ).symm π) i
  rwa [Equiv.apply_symm_apply] at h

theorem block_stock_map (a b : ℕ) (π : CoreOrd I t ρ) :
    (intervalSites I t ρ a b).map (physicalOrder I t ρ π).toEmbedding =
      ((interval I t ρ a b).map π.toEmbedding).map (stock I t ρ) := by
  unfold intervalSites
  rw [Finset.map_map,Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro i
  exact physicalOrder_at I t ρ π i

def headKey (a : ℕ) (π : CoreOrd I t ρ) := markedBlockMask (future I t ρ a) (fun _ => True) π

def realCost (a b : ℕ) (hlt : a < b) (hb : b ≤ N I t ρ) (δ : ℝ) (π : CoreOrd I t ρ) : ℝ :=
  let ref := (coreOrder I t ρ).symm π
  (blockWindow I t ρ a b hlt hb ref).alternative δ (stateAfter I ref.val (cut I t ρ a)) ref.val

/-- This comparison cost only reads the physical word of the specified
block, its initial state, and its filler calendar fixed independently
of the core permutation. -/
theorem cost_eq_from_prefix (a b : ℕ) (hlt : a < b) (hb : b ≤ N I t ρ) (δ : ℝ) (π σ : CoreOrd I t ρ)
    (he : ∀ i : Fin (N I t ρ), i.val < b → π i = σ i) :
    realCost I t ρ a b hlt hb δ π = realCost I t ρ a b hlt hb δ σ := by
  let refπ := (coreOrder I t ρ).symm π
  let refσ := (coreOrder I t ρ).symm σ
  let Wπ := blockWindow I t ρ a b hlt hb refπ
  let Wσ := blockWindow I t ρ a b hlt hb refσ
  have hP (j : Label I) (hj : j.val < cut I t ρ b) : refπ.val j = refσ.val j := by
    by_cases h : j ∈ coreSites I t ρ
    · have hh : j ∈ Set.range (site I t ρ) := by
        rw [site,Finset.range_orderEmbOfFin]; exact h
      obtain ⟨k,rfl⟩ := hh
      exact (physicalOrder_at I t ρ π k).trans ((congrArg (stock I t ρ) (he k ((cut_site I t ρ b k).mp hj))).trans (physicalOrder_at I t ρ σ k).symm)
    · exact (refπ.property j h).trans (refσ.property j h).symm
  have hm : stateAfter I refπ.val (cut I t ρ a) = stateAfter I refσ.val (cut I t ρ a) :=
    state_eq_outside I _ _ _ (fun j hj => hP j (hj.trans_le (cut_mono I t ρ hlt.le)))
  have hL (j : Label I) (hj : j ∈ physicalInterval I t ρ a b) : refπ.val j = refσ.val j :=
    hP j ((mem_physicalInterval I t ρ a b j).mp hj).2
  have hword : (physicalInterval I t ρ a b).map (I.size ∘ refπ.val) = (physicalInterval I t ρ a b).map (I.size ∘ refσ.val) :=
    List.map_congr_left (fun j hj => congrArg I.size (hL j hj))
  have hfiller : Wπ.filler refπ.val = Wσ.filler refσ.val := by
    unfold RealBlockWindow.filler
    change ((physicalInterval I t ρ a b).filter _).map (I.size ∘ refπ.val) = ((physicalInterval I t ρ a b).filter _).map (I.size ∘ refσ.val)
    exact List.map_congr_left (fun j hj => congrArg I.size (hL j (List.mem_filter.mp hj).1))
  have hcut : Wπ.cutoffBudget = Wσ.cutoffBudget := by
    unfold RealBlockWindow.cutoffBudget
    change (intervalSites I t ρ a b).card+2+⌈2*(Wπ.filler refπ.val).sum/t⌉₊ = _
    rw [hfiller]
    rfl
  have hcore : (List.ofFn ((intervalSites I t ρ a b).orderEmbOfFin rfl)).map (I.size ∘ refπ.val) =
      (List.ofFn ((intervalSites I t ρ a b).orderEmbOfFin rfl)).map (I.size ∘ refσ.val) := by
    rw [← coreWord_filter I t ρ refπ,← coreWord_filter I t ρ refσ,hword]
  change Wπ.alternative δ (stateAfter I refπ.val (cut I t ρ a)) refπ.val =
    Wσ.alternative δ (stateAfter I refσ.val (cut I t ρ a)) refσ.val
  unfold RealBlockWindow.alternative RealBlockWindow.high
  rw [hm,hcut]
  split
  · dsimp only [Wπ,Wσ,blockWindow,physicalAdded]
    rw [hword]
  · dsimp only [Wπ,Wσ,blockWindow,physicalAdded]
    rw [hcore]

private theorem head_cost_transport (a b : ℕ) (hlt : a < b) (hb : b ≤ N I t ρ) (δ : ℝ)
    (ref : CoreFiber I t ρ) (η : FrozenOutside (remainingSites I t ρ a) ref.val) :
    let κ := headEquiv I t ρ a ref
    let α := (κ.symm η).val
    let W := blockWindow I t ρ a b hlt hb ref
    let s := stateAfter I ref.val (cut I t ρ a)
    realCost I t ρ a b hlt hb δ α = W.alternative δ s η.val := by
  dsimp only
  let κ := headEquiv I t ρ a ref
  let α := (κ.symm η).val
  let η' := (coreOrder I t ρ).symm α
  have he : η'.val = η.val := by
    have h := headEquiv_report I t ρ a ref (κ.symm η)
    change (κ (κ.symm η)).val = η'.val at h
    rw [κ.apply_symm_apply] at h
    exact h.symm
  let W := blockWindow I t ρ a b hlt hb ref
  let W' := blockWindow I t ρ a b hlt hb η'
  have hs : stateAfter I η'.val (cut I t ρ a) = stateAfter I ref.val (cut I t ρ a) := by
    rw [he]
    exact same_physical_head I t ρ ref a η
  have hfill : W'.filler η'.val = W.filler ref.val := by
    have H := W.filler_fixed η
    -- Both sides use the same physical positions and the same core flags.
    change ((physicalInterval I t ρ a b).filter (fun i => decide (i ∉ intervalSites I t ρ a b))).map (I.size ∘ η'.val) =
      ((physicalInterval I t ρ a b).filter (fun i => decide (i ∉ intervalSites I t ρ a b))).map (I.size ∘ ref.val)
    rw [he]
    exact H
  have hB : W'.cutoffBudget = W.cutoffBudget := by
    unfold RealBlockWindow.cutoffBudget
    change (intervalSites I t ρ a b).card+2+⌈2*(W'.filler η'.val).sum/t⌉₊ = _
    rw [hfill]
    rfl
  change W'.alternative δ (stateAfter I η'.val (cut I t ρ a)) η'.val = _
  rw [hs]
  unfold RealBlockWindow.alternative RealBlockWindow.high
  rw [hB]
  split
  · exact congrArg (physicalAdded I (stateAfter I ref.val (cut I t ρ a)) (physicalInterval I t ρ a b)) he
  · exact congrArg (physicalAdded I (stateAfter I ref.val (cut I t ρ a)) (List.ofFn ((intervalSites I t ρ a b).orderEmbOfFin rfl))) he

set_option maxHeartbeats 1400000 in
/-- The bias for the actual block on the coarse core history. The
residual CDF is from exactly the same remaining label set. -/
theorem core_head_bias (a b : ℕ) (hlt : a < b) (hb : b ≤ N I t ρ) (δ : ℝ) (hd : 0 < δ) (ht : 0 < t)
    (ref : CoreFiber I t ρ) :
    let J := coreInst I t ρ (Nat.zero_lt_of_lt (hlt.trans_le hb))
    let π := coreOrder I t ρ ref
    let E := residualCDFError I t ρ (coreSize I t ρ) a π
    fiberMean (headKey I t ρ a) (fun σ => realCost I t ρ a b hlt hb δ σ-
      (13/10:ℝ)*restrictedCost J ((interval I t ρ a b).map σ.toEmbedding)) (headKey I t ρ a π) ≤
      272*(1+((b-a:ℕ):ℝ)^(7/8:ℝ))+2*((b-a:ℕ):ℝ)*(δ+2*E) := by
  dsimp only
  let J := coreInst I t ρ (Nat.zero_lt_of_lt (hlt.trans_le hb))
  let π := coreOrder I t ρ ref
  let W := blockWindow I t ρ a b hlt hb ref
  let s := stateAfter I ref.val (cut I t ρ a)
  let R := interval I t ρ a b
  let E := residualCDFError I t ρ (coreSize I t ρ) a π
  let P (_ : Fin (N I t ρ)) : Prop := True
  let F := future I t ρ a
  have hp : freeBlockPositions F P π = F := by ext i; simp [freeBlockPositions,P]
  let g : FrozenOutside (freeBlockPositions F P π) π ≃ FrozenOutside F π :=
    Equiv.subtypeEquivRight (fun _ => by simp only [hp])
  let e := ((marked_block_fiber F P π).trans g).trans (headEquiv I t ρ a ref)
  have hleg : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1 := fun x hx => ⟨((prefix_invariant I ref.val _).1 x hx).1.le,((prefix_invariant I ref.val _).1 x hx).2⟩
  have h := W.real_block_bias δ hd ht s hleg (Nat.zero_lt_of_lt (hlt.trans_le hb)) (coreSize I t ρ) E
    (residualCDFError_nonneg I t ρ _ _ _) (residualCDFError_at I t ρ a ref (hlt.trans_le hb))
  have hc : W.ordinary.card = b-a := by
    change (intervalSites I t ρ a b).card = _
    rw [intervalSites,Finset.card_map,interval_card I t ρ hlt.le hb]
  rw [hc] at h
  let c (η : HeadFiber I (remainingSites I t ρ a) ref.val) := W.alternative δ s η.val-
    (13/10:ℝ)*restrictedCost I (W.ordinary.map η.val.toEmbedding)
  have he (σ : {σ // headKey I t ρ a σ = headKey I t ρ a π}) :
      realCost I t ρ a b hlt hb δ σ.val-(13/10:ℝ)*restrictedCost J (R.map σ.val.toEmbedding) = c (e σ) := by
    have ha : ((headEquiv I t ρ a ref).symm (e σ)).val = σ.val := by
      change ((headEquiv I t ρ a ref).symm (headEquiv I t ρ a ref (g (marked_block_fiber F P π σ)))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    have hreport := headEquiv_report I t ρ a ref ((headEquiv I t ρ a ref).symm (e σ))
    rw [(headEquiv I t ρ a ref).apply_symm_apply,ha] at hreport
    have hmap := block_stock_map I t ρ a b σ.val
    change W.ordinary.map ((coreOrder I t ρ).symm σ.val).val.toEmbedding = _ at hmap
    unfold c
    rw [hreport,hmap]
    have hr : restrictedCost I ((R.map σ.val.toEmbedding).map (stock I t ρ)) = restrictedCost J (R.map σ.val.toEmbedding) := (restrictedCost_map_exact I _ _ _).symm
    rw [hr]
    have ht := head_cost_transport I t ρ a b hlt hb δ ref (e σ)
    dsimp only at ht
    rw [ha] at ht
    exact congrArg (fun n : ℝ => n-(13/10:ℝ)*restrictedCost J (R.map σ.val.toEmbedding)) ht
  unfold fiberMean
  rw [show (fun σ : {σ // headKey I t ρ a σ = headKey I t ρ a π} => realCost I t ρ a b hlt hb δ σ.val -
      (13/10:ℝ)*restrictedCost J (R.map σ.val.toEmbedding)) = (fun σ => c (e σ)) from funext he]
  exact (mean_comp e c).le.trans h

end CoreCalendar
end
end BFAsymptotic
