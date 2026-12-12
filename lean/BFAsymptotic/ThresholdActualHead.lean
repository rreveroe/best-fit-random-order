import BFAsymptotic.ThresholdPhysicalBlockMean
import BFAsymptotic.ThresholdBucketCDF
import BFAsymptotic.ThresholdLowInventory

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

theorem fillerVolume_filter_sum (t : ℝ) (xs : List ℝ) : fillerVolume t xs = (xs.filter (fun a => decide (a≤t))).sum := by
  induction xs with
  | nil => simp [fillerVolume]
  | cons x xs ih =>
    have he : fillerVolume t (x::xs) = (if x ≤ t then x else 0)+fillerVolume t xs := by
      unfold fillerVolume
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
    rw [he,ih]
    by_cases h : x ≤ t <;> simp [h]

/-- Sizes outside T are fixed. Every free position retains a label
from its original remaining stock; in particular core flags cannot
change inside the history fiber. -/
theorem frozen_inclusion {n : ℕ} (T : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) (π : FrozenOutside T ρ)
    (i : Fin n) (hi : i ∈ T) : ρ.symm (π.val i) ∈ T := by
  by_contra hn
  have h := π.property _ hn
  rw [Equiv.apply_symm_apply] at h
  have e : i = ρ.symm (π.val i) := π.val.injective h.symm
  exact hn (e ▸ hi)

/-- The physical positions and core positions of a fixed block. The
partition condition excludes future core positions outside this block
but does not impose a condition on the behavior of BF in it. -/
structure RealBlockWindow (I : Instance) (t : ℝ) (T : Finset (Label I)) (ρ : Order I) where
  positions : List (Label I)
  increasing : positions.Pairwise (· < ·)
  ordinary : Finset (Label I)
  ordinary_pos : 0 < ordinary.card
  ordinary_subset : ordinary ⊆ T
  ordinary_mem : ∀ i ∈ ordinary, i ∈ positions
  relevant : ∀ i ∈ positions, i ∈ T → i ∈ ordinary
  unexposedCore : ∀ i ∈ T, t < I.size (ρ i)
  exposedFiller : ∀ i ∈ positions, i ∉ ordinary → I.size (ρ i) ≤ t

namespace RealBlockWindow
variable {I : Instance} {t : ℝ} {T : Finset (Label I)} {ρ : Order I} (W : RealBlockWindow I t T ρ)

def word (π : Order I) : List ℝ := W.positions.map (I.size ∘ π)

def filler (π : Order I) : List ℝ := (W.positions.filter (fun i => decide (i ∉ W.ordinary))).map (I.size ∘ π)

def cutoffBudget : ℕ := W.ordinary.card+2+⌈2*(W.filler ρ).sum/t⌉₊

def high (δ : ℝ) (s : State) : Prop := (1+⌊1/δ⌋₊)*W.cutoffBudget < (wideAtHead s t).card

def alternative (δ : ℝ) (s : State) (π : Order I) : ℝ :=
  if W.high δ s then physicalAdded I s W.positions π
  else physicalAdded I s (List.ofFn (W.ordinary.orderEmbOfFin rfl)) π

private theorem type_exact (π : HeadFiber I T ρ) (i : Label I) (hi : i ∈ W.positions) :
    t < I.size (π.val i) ↔ i ∈ W.ordinary := by
  constructor
  · intro h
    by_contra hno
    have hh : i ∉ T := fun hiT => hno (W.relevant i hi hiT)
    rw [π.property i hh] at h
    exact (not_le_of_gt h) (W.exposedFiller i hi hno)
  · intro h
    have hf := W.unexposedCore _ (frozen_inclusion T ρ π _ (W.ordinary_subset h))
    rwa [Equiv.apply_symm_apply] at hf

theorem filler_fixed (π : HeadFiber I T ρ) : W.filler π.val = W.filler ρ := by
  unfold filler
  apply List.map_congr_left
  intro i hi
  have h := List.mem_filter.mp hi
  have ht : i ∉ T := fun H => (of_decide_eq_true h.2) (W.relevant i h.1 H)
  exact congrArg I.size (π.property i ht)

private theorem filter_filler (π : HeadFiber I T ρ) : (W.word π.val).filter (fun x => decide (x≤t)) = W.filler ρ := by
  unfold word
  rw [List.filter_map,← W.filler_fixed π]
  unfold filler
  congr 1
  apply List.filter_congr
  intro i hi
  have H : I.size (π.val i) ≤ t ↔ i ∉ W.ordinary := by
    rw [← W.type_exact π i hi,not_lt]
  by_cases h : I.size (π.val i) ≤ t
  · rw [show ((fun x => decide (x≤t)) ∘ (I.size ∘ π.val)) i = true from decide_eq_true h,decide_eq_true (H.mp h)]
  · rw [show ((fun x => decide (x≤t)) ∘ (I.size ∘ π.val)) i = false from decide_eq_false h,decide_eq_false (fun h' => h (H.mpr h'))]

theorem filter_core (π : HeadFiber I T ρ) : (W.word π.val).filter (fun x => decide (t<x)) =
    (List.ofFn (W.ordinary.orderEmbOfFin rfl)).map (I.size ∘ π.val) := by
  unfold word
  rw [List.filter_map,← sorted_positions_filter W.positions W.ordinary W.increasing W.ordinary_mem]
  congr 1
  apply List.filter_congr
  intro i hi
  have he := W.type_exact π i hi
  by_cases hh : t < I.size (π.val i)
  · exact (decide_eq_true hh).trans (decide_eq_true (he.mp hh)).symm
  · exact (decide_eq_false hh).trans (decide_eq_false (fun h' => hh (he.mpr h'))).symm

theorem real_high_band (δ : ℝ) (hd : 0 < δ) (ht : 0 < t) (s : State) (F : ℝ → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hh : W.high δ s) :
    ∃ lo hi, t ≤ lo ∧ lo ≤ hi ∧ F hi-F lo ≤ δ ∧
      ∀ π : HeadFiber I T ρ, ∃ p : Fin s.length, (lo ≤ 1-s.get p ∧ 1-s.get p ≤ hi) ∧
        ∀ i : Fin (W.word π.val).length, blockDest s (W.word π.val) i ≠ p.val := by
  obtain ⟨lo,hi,hlo,hhi,hcdf,h⟩ := high_head_bucket_band s t ht F δ hd hF W.cutoffBudget hh
  refine ⟨lo,hi,hlo,hhi,hcdf,fun π => ?_⟩
  have hpos (x : ℝ) (hx : x ∈ W.word π.val) : 0 < x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact I.size_pos _
  have hbound : (((W.word π.val).filter (fun x => decide (t < x))).length:ℝ)+1+2*fillerVolume t (W.word π.val)/t ≤ W.cutoffBudget := by
    rw [W.filter_core π,List.length_map,List.length_ofFn,fillerVolume_filter_sum,W.filter_filler π]
    have he := Nat.le_ceil (2*(W.filler ρ).sum/t)
    unfold cutoffBudget
    push_cast
    linarith only [he]
  obtain ⟨p,h₁,h₂,h₃⟩ := h (W.word π.val) hpos hbound
  exact ⟨p,⟨h₁,h₂⟩,h₃⟩

set_option maxHeartbeats 1200000 in
/-- U4-S actual fixed-head bias. High and low both run their true
replacement on every allowed continuation. The assumptions on the CDF
are purely on the residual population, never a conditional cost bound. -/
theorem real_block_bias (δ : ℝ) (hd : 0 < δ) (ht : 0 < t) (s : State) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1)
    {N : ℕ} (hn : 0 < N) (fullSize : Fin N → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hCDF : ∀ z, |populationFraction (fun j : Fin T.card => I.size (ρ (T.equivFin.symm j).val) ≤ z)-
      populationFraction (fun i => fullSize i ≤ z)| ≤ E) :
    mean (fun π : HeadFiber I T ρ => W.alternative δ s π.val-(13/10:ℝ)*restrictedCost I (W.ordinary.map π.val.toEmbedding)) ≤
      272*(1+(W.ordinary.card:ℝ)^(7/8:ℝ))+2*(W.ordinary.card:ℝ)*(δ+2*E) := by
  by_cases H : W.high δ s
  · let F (x : ℝ) := populationFraction (fun i => fullSize i ≤ x)
    obtain ⟨lo,hi,hlo,hhi,hcdf,hsurv⟩ := W.real_high_band δ hd ht s F (fun _ => fraction_bounds _) H
    have hfill (π : HeadFiber I T ρ) (i : Label I) (hi' : i ∈ W.positions) (hin : i ∉ W.ordinary) : I.size (π.val i) ≤ lo :=
      (le_of_not_gt (fun hh => hin ((W.type_exact π i hi').mp hh))).trans hlo
    have h := physical_high_head_mean I W.positions T W.ordinary ρ s lo hi hs W.increasing W.ordinary_subset W.ordinary_mem hfill hsurv
    have hb := frozen_band_mean T W.ordinary W.ordinary_subset ρ (fun i => lo < I.size i ∧ I.size i ≤ hi)
    have ht' : 0 < T.card := W.ordinary_pos.trans_le (Finset.card_le_card W.ordinary_subset)
    letI : Nonempty (Fin T.card) := ⟨⟨0,ht'⟩⟩
    letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
    have he := band_fraction_le fullSize (fun j : Fin T.card => I.size (ρ (T.equivFin.symm j).val)) lo hi δ E hhi hcdf hCDF
    have hφ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) W.ordinary.card)
    have hsame (π : HeadFiber I T ρ) : (↑((@Finset.filter (Label I) (fun i => lo < I.size (π.val i) ∧ I.size (π.val i) ≤ hi) (Classical.decPred _) W.ordinary).card):ℝ) = (windowBand I W.ordinary lo hi π.val:ℝ) := by
      unfold windowBand
      apply congrArg (fun F : Finset (Label I) => (F.card:ℝ))
      ext i; simp only [Finset.mem_filter]
    have hB := (congrArg (fun f : HeadFiber I T ρ → ℝ => mean f) (funext hsame)).symm.trans hb
    rw [show (fun π : HeadFiber I T ρ => W.alternative δ s π.val-(13/10:ℝ)*restrictedCost I (W.ordinary.map π.val.toEmbedding)) =
      fun π => physicalAdded I s W.positions π.val-(13/10:ℝ)*restrictedCost I (W.ordinary.map π.val.toEmbedding) from funext (fun _ => by simp only [alternative,if_pos H])]
    linarith only [h,hB,hφ]
  · have h := physical_low_head_mean I T W.ordinary W.ordinary_subset ρ s hs W.ordinary_pos
    dsimp only at h
    have hnon : 0 ≤ 2*(W.ordinary.card:ℝ)*(δ+2*E) := by positivity
    have HH : _ ≤ 272*(1+(W.ordinary.card:ℝ)^(7/8:ℝ)) := h
    refine le_trans ?_ (le_add_of_nonneg_right hnon)
    simpa only [alternative,if_neg H] using HH

end RealBlockWindow
end
end BFAsymptotic
