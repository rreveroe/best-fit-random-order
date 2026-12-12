import BFAsymptotic.ThresholdNestedHistory
import BFAsymptotic.ThresholdLowWarmMean

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

abbrev HeadFiber (I : Instance) (T : Finset (Label I)) (ρ : Order I) := FrozenOutside T ρ

def physicalAdded (I : Instance) (s : State) (l : List (Label I)) (π : Order I) : ℝ :=
  ((runFrom s (l.map (I.size ∘ π))).length-s.length : ℕ)

def windowBand (I : Instance) (R : Finset (Label I)) (lo hi : ℝ) (π : Order I) : ℕ :=
  (R.filter (fun i => lo < I.size (π i) ∧ I.size (π i) ≤ hi)).card

private theorem filtered_length_card {A : Type*} [DecidableEq A] (l : List A) (hl : l.Nodup) (R : Finset A)
    (P : A → Prop) [DecidablePred P] (hm : ∀ a ∈ l, P a → a ∈ R) (hR : ∀ a ∈ R, a ∈ l) :
    (l.filter (fun i => decide (P i))).length = (R.filter P).card := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  apply congrArg Finset.card
  ext a
  simp only [List.mem_toFinset,List.mem_filter,Finset.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨hm a h.1 h.2,h.2⟩,fun h => ⟨hR a h.1,h.2⟩⟩

set_option maxHeartbeats 1500000 in
/-- On the coarse history of a physical high block, refine only by the
raw mask (remaining unordered wide stock and all complementary labels).
On each fine fiber replay is verified, not postulated. Averaging pays
exactly the coarse-history band count. -/
theorem physical_high_head_mean (I : Instance) (l : List (Label I)) (T R : Finset (Label I)) (ρ : Order I)
    (s : State) (lo hi : ℝ) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1)
    (hl : l.Pairwise (· < ·)) (hRT : R ⊆ T) (hR : ∀ i ∈ R, i ∈ l)
    (hfiller : ∀ π : HeadFiber I T ρ, ∀ i ∈ l, i ∉ R → I.size (π.val i) ≤ lo)
    (hsurv : ∀ π : HeadFiber I T ρ, ∃ p : Fin s.length, (lo ≤ 1-s.get p ∧ 1-s.get p ≤ hi) ∧
        ∀ i : Fin (l.map (I.size ∘ π.val)).length, blockDest s (l.map (I.size ∘ π.val)) i ≠ p.val) :
    mean (fun π : HeadFiber I T ρ => physicalAdded I s l π.val-(13/10:ℝ)*restrictedCost I (R.map π.val.toEmbedding)) ≤
      2*mean (fun π : HeadFiber I T ρ => (windowBand I R lo hi π.val:ℝ))+272*(1+(R.card:ℝ)^(7/8:ℝ)) := by
  let Ω := HeadFiber I T ρ
  letI : Nonempty Ω := ⟨⟨ρ,fun _ _ => rfl⟩⟩
  let P (a : Label I) := hi < I.size a
  let key (π : Ω) := markedBlockMask R P π.val
  let reward (π : Ω) := physicalAdded I s l π.val
  let budget (π : Ω) := (restrictedCost I (R.map π.val.toEmbedding):ℝ)
  let band (π : Ω) := (windowBand I R lo hi π.val:ℝ)
  refine average_refined_block_bias key reward budget band _ ?_
  intro k hk
  let ref := (Classical.choice hk).val
  have href : key ref = k := (Classical.choice hk).property
  rw [← href]
  let Q := freeBlockPositions R P ref.val
  let e := nested_mask_equiv T R ρ P ref hRT
  let F := FrozenOutside Q ref.val
  letI : Nonempty F := ⟨⟨ref.val,fun _ _ => rfl⟩⟩
  have hQR : Q ⊆ R := Finset.filter_subset _ _
  have hdr := physical_mask_high_budget I l R ref.val lo hi s hs hl hR (hfiller ref) (fun π => hsurv (e.symm π).val)
  dsimp only at hdr
  have he := filtered_length_card l hl.nodup R (fun i => lo < I.size (ref.val i) ∧ I.size (ref.val i) ≤ hi)
    (fun i hi hp => by by_contra hn; exact (not_le_of_gt hp.1) (hfiller ref i hi hn)) hR
  change (l.filter (fun i => decide (lo < I.size (ref.val i) ∧ I.size (ref.val i) ≤ hi))).length = _ at he
  rw [he] at hdr
  have hQ : ((Q.card:ℝ)^(7/8:ℝ)) ≤ (R.card:ℝ)^(7/8:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Finset.card_le_card hQR) (by norm_num)
  have hconst (π : F) : budget (e.symm π).val = budget ref ∧ band (e.symm π).val = band ref := by
    constructor
    · exact congrArg (fun r => (restrictedCost I r:ℝ)) (frozen_image_eq Q R ref.val π hQR)
    · have h (i : Label I) (_ : i ∈ R) :
        (lo < I.size (π.val i) ∧ I.size (π.val i) ≤ hi) ↔ (lo < I.size (ref.val i) ∧ I.size (ref.val i) ≤ hi) := by
        by_cases hj : i ∈ Q
        · let j := Q.equivFin ⟨i,hj⟩
          have he := uniformOutside_witness Q ref.val π j
          rw [show Q.equivFin.symm j = ⟨i,hj⟩ from Q.equivFin.symm_apply_apply _] at he
          have hπ : hi < I.size (π.val i) := by
            rw [he]
            exact (Finset.mem_filter.mp (Q.equivFin.symm (frozen_order_fin Q ref.val π j)).property).2
          have hr : hi < I.size (ref.val i) := (Finset.mem_filter.mp hj).2
          exact ⟨fun h => (not_le_of_gt hπ h.2).elim,fun h => (not_le_of_gt hr h.2).elim⟩
        · rw [π.property i hj]
      change (windowBand I R lo hi π.val:ℝ) = (windowBand I R lo hi ref.val:ℝ)
      unfold windowBand
      congr 2
      exact Finset.filter_congr h
  let g (π : F) := reward (e.symm π).val-(13/10:ℝ)*budget ref-2*band ref
  have heq : (fun π : {π : Ω // key π = key ref} => reward π.val-(13/10:ℝ)*budget π.val-2*band π.val) =
      fun π => g (e π) := by
    funext π
    have hc := hconst (e π)
    rw [e.symm_apply_apply] at hc
    simp only [g,e.symm_apply_apply,hc.1,hc.2]
  rw [heq,mean_comp e]
  have hg : mean g = (mean fun π : F => physicalAdded I s l π.val)-(13/10:ℝ)*budget ref-2*band ref := by
    have ha := mean_const (X := F) ((13/10:ℝ)*budget ref)
    have hb := mean_const (X := F) (2*band ref)
    change mean (fun π : F => physicalAdded I s l π.val-(13/10:ℝ)*budget ref-2*band ref) = _
    unfold mean at ha hb ⊢
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_div,sub_div,ha,hb]
  rw [hg]
  change (mean fun π : F => physicalAdded I s l π.val) ≤ (13/10:ℝ)*budget ref + 2*band ref + 272*(1+(Q.card:ℝ)^(7/8:ℝ)) at hdr
  linarith only [hdr,hQ]

/-- The true low-inventory replacement is computed on every word in
its fiber, regardless of whether the full physical block encounters
an interfering filler later. -/
theorem physical_low_head_mean (I : Instance) (T R : Finset (Label I)) (hR : R ⊆ T) (ρ : Order I)
    (s : State) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) (hr : 0 < R.card) :
    let Y (π : Order I) := physicalAdded I s (List.ofFn (R.orderEmbOfFin rfl)) π
    mean (fun π : HeadFiber I T ρ => Y π.val-(13/10:ℝ)*restrictedCost I (R.map π.val.toEmbedding)) ≤
      272*(1+(R.card:ℝ)^(7/8:ℝ)) := by
  dsimp only
  let Ω := HeadFiber I T ρ
  letI : Nonempty Ω := ⟨⟨ρ,fun _ _ => rfl⟩⟩
  let P (_ : Label I) : Prop := True
  let key (π : Ω) := markedBlockMask R P π.val
  let Y (π : Order I) := physicalAdded I s (List.ofFn (R.orderEmbOfFin rfl)) π
  apply mean_le_of_fiber_mean_le key
  intro k hk
  let ref := (Classical.choice hk).val
  have href : key ref = k := (Classical.choice hk).property
  rw [← href]
  have hq : freeBlockPositions R P ref.val = R := by ext i; simp [freeBlockPositions,P]
  let e0 := nested_mask_equiv T R ρ P ref hR
  let eqF : FrozenOutside (freeBlockPositions R P ref.val) ref.val ≃ FrozenOutside R ref.val :=
    Equiv.subtypeEquivRight (fun π => by simp only [hq])
  let e : {π : Ω // key π = key ref} ≃ FrozenOutside R ref.val := e0.trans eqF
  let σ := chronologicalFrozen R rfl ref.val
  let stock := chronologicalStock R rfl ref.val
  let J := substockInstance I hr stock
  let γ := e.trans σ
  let f (π : Order J) := (((runFrom s (List.ofFn (fun i => J.size (π i)))).length-s.length:ℕ):ℝ)
  let D := restrictedCost I (R.map ref.val.toEmbedding)
  have hd : (restrictedCost J Finset.univ:ℝ) ≤ D := by
    exact_mod_cast substock_restricted_le I hr stock _ (fun i => Finset.mem_map.mpr ⟨R.orderEmbOfFin rfl i,R.orderEmbOfFin_mem rfl i,rfl⟩)
  have hword (π : FrozenOutside R ref.val) : (List.ofFn (R.orderEmbOfFin rfl)).map (I.size ∘ π.val) =
      List.ofFn (fun i => J.size (σ π i)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact congrArg I.size (chronological_label_eq R rfl ref.val π i).symm
  have he (π : {π : Ω // key π = key ref}) : (e π).val = π.val.val := rfl
  have h (π : {π : Ω // key π = key ref}) : Y π.val.val-(13/10:ℝ)*restrictedCost I (R.map π.val.val.toEmbedding) =
      f (γ π)-(13/10:ℝ)*D := by
    have H := frozen_image_eq R R ref.val (e π) (Finset.Subset.refl R)
    rw [he π] at H
    dsimp only [Y,physicalAdded,f,γ,Equiv.trans_apply,D]
    have hw := hword (e π)
    rw [he π] at hw
    rw [H]
    exact congrArg (fun w : List ℝ => (((runFrom s w).length-s.length:ℕ):ℝ)-(13/10:ℝ)*D) hw
  have heq : (fun π : {π : Ω // key π = key ref} => Y π.val.val-(13/10:ℝ)*restrictedCost I (R.map π.val.val.toEmbedding)) =
      fun π => (fun a => f a-(13/10:ℝ)*D) (γ π) := funext h
  change (mean fun π : {π : Ω // key π = key ref} => Y π.val.val-(13/10:ℝ)*restrictedCost I (R.map π.val.val.toEmbedding)) ≤ _
  rw [heq]
  apply le_trans (le_of_eq (mean_comp γ (fun a : Order J => f a-(13/10:ℝ)*D)))
  have hmean := low_core_replay_mean J s hs
  change mean f ≤ (13/10:ℝ)*restrictedCost J Finset.univ+272*(1+(R.card:ℝ)^(7/8:ℝ)) at hmean
  have hm : mean (fun a : Order J => f a-(13/10:ℝ)*D) = mean f-(13/10:ℝ)*D := by
    have hc := mean_const (X := Order J) ((13/10:ℝ)*D)
    unfold mean at hc ⊢
    rw [Finset.sum_sub_distrib,sub_div,hc]
  change mean (fun a : Order J => f a-(13/10:ℝ)*D) ≤ _
  rw [hm]
  linarith only [hmean,hd]

end
end BFAsymptotic
