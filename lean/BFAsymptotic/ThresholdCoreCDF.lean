import BFAsymptotic.ThresholdCoreHistory

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

private theorem fraction_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → Prop) :
    populationFraction (fun a => p (e a)) = populationFraction p := by
  unfold populationFraction
  rw [Fintype.card_congr e]
  congr 2
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

private theorem map_filter_count {n r : ℕ} (e : Fin r ↪ Fin n) (p : Fin n → Prop) :
    ((Finset.univ.map e).filter p).card = (Finset.univ.filter (fun a => p (e a))).card := by
  rw [Finset.filter_map]
  rw [Finset.card_map]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]

private theorem normalized_deviation_at {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (e : Fin r ↪ Fin m) (s : Fin m → ℝ) (z : ℝ) :
    |populationFraction (fun i => s (e i) ≤ z)-populationFraction (fun i => s i ≤ z)| ≤
      thresholdDeviation (· ≤ ·) s r (Finset.univ.map e)/(r:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have H := thresholdDeviation_at r (Finset.univ.map e) s (· ≤ ·) z
  have hcard := map_filter_count e (fun i => s i ≤ z)
  rw [hcard] at H
  unfold populationFraction
  simp only [Fintype.card_fin]
  apply (le_div_iff₀ hr').2
  have he (a b : ℝ) : |a/(r:ℝ)-b/m| * (r:ℝ) = |a-b*((r:ℝ)/m)| := by
    calc
      _ = |(a/(r:ℝ)-b/m)*(r:ℝ)| := by rw [abs_mul,abs_of_pos hr']
      _ = _ := by congr 1; field_simp [hr'.ne',hm']
  exact (he _ _).le.trans H

namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

def coreSize (i : Fin (N I t ρ)) : ℝ := I.size (stock I t ρ i)

theorem future_card (a : ℕ) (ha : a ≤ N I t ρ) : (future I t ρ a).card = N I t ρ - a := by
  have H := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin (N I t ρ)))) (fun i => i.val < a)
  have hh := prefix_indices_card (N I t ρ) a ha
  simp only [not_lt,Finset.card_univ,Fintype.card_fin,hh] at H
  unfold future
  omega

private def remainderEquiv (a : ℕ) : ↥(future I t ρ a) ≃ ↥(remainingSites I t ρ a) :=
  Equiv.ofBijective (fun i => ⟨site I t ρ i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩) (by
    refine ⟨fun i j h => Subtype.ext ((site I t ρ).injective (congrArg (fun y : ↥(remainingSites I t ρ a) => y.val) h)),?_⟩
    intro i
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp i.property
    exact ⟨⟨j,hj⟩,Subtype.ext he⟩)

private theorem remaining_eq_map (a : ℕ) (π : Equiv.Perm (Fin (N I t ρ))) :
    ((Finset.univ : Finset (Fin (future I t ρ a).card)).map
      (((future I t ρ a).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)).trans π.toEmbedding)) =
    (future I t ρ a).map π.toEmbedding := by
  rw [← Finset.map_map]
  congr 1
  ext i
  constructor
  · rintro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact ((future I t ρ a).equivFin.symm j).property
  · intro hi
    exact Finset.mem_map.mpr ⟨(future I t ρ a).equivFin ⟨i,hi⟩,Finset.mem_univ _,by
      simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply,Function.Embedding.subtype_apply]⟩

set_option maxHeartbeats 1800000 in
/-- This CDF bound is uniform over thresholds of the actual remainder,
so the chosen band can depend on all previously seen labels. -/
theorem residualCDFError_at (a : ℕ) (ref : CoreFiber I t ρ) (ha : a < N I t ρ) (z : ℝ) :
    |populationFraction (fun j : Fin (remainingSites I t ρ a).card => I.size (ref.val ((remainingSites I t ρ a).equivFin.symm j).val) ≤ z)-
      populationFraction (fun i => coreSize I t ρ i ≤ z)| ≤ residualCDFError I t ρ (coreSize I t ρ) a (coreOrder I t ρ ref) := by
  let P := future I t ρ a
  let T := remainingSites I t ρ a
  let π := coreOrder I t ρ ref
  let h := T.equivFin.symm.trans ((remainderEquiv I t ρ a).symm.trans P.equivFin)
  let f := (P.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)).trans π.toEmbedding
  have he (j : Fin T.card) : I.size (ref.val (T.equivFin.symm j).val) = coreSize I t ρ (f (h j)) := by
    let i := (remainderEquiv I t ρ a).symm (T.equivFin.symm j)
    have hh : site I t ρ i.val = (T.equivFin.symm j).val := congrArg Subtype.val (Equiv.apply_symm_apply (remainderEquiv I t ρ a) _)
    rw [← hh,report]
    change I.size (stock I t ρ (π i.val)) = I.size (stock I t ρ (π ((P.equivFin.symm (P.equivFin i)).val)))
    rw [Equiv.symm_apply_apply]
  have hp : populationFraction (fun j : Fin T.card => I.size (ref.val (T.equivFin.symm j).val) ≤ z) =
      populationFraction (fun j : Fin P.card => coreSize I t ρ (f j) ≤ z) := by
    let g (j : Fin P.card) := coreSize I t ρ (f j) ≤ z
    have hh : (fun j : Fin T.card => I.size (ref.val (T.equivFin.symm j).val) ≤ z) = fun j => g (h j) :=
      funext (fun j => congrArg (fun x : ℝ => x ≤ z) (he j))
    exact (congrArg (fun p : Fin T.card → Prop => populationFraction p) hh).trans (fraction_equiv h g)
  refine (congrArg (fun x : ℝ => |x-populationFraction (fun i => coreSize I t ρ i ≤ z)|) hp).le.trans ?_
  have hm : 0 < N I t ρ := Nat.zero_lt_of_lt ha
  have hr : 0 < P.card := by dsimp [P]; rw [future_card I t ρ a ha.le]; omega
  have hb := normalized_deviation_at hm hr f (coreSize I t ρ) z
  change _ ≤ thresholdDeviation (· ≤ ·) (coreSize I t ρ) P.card (Finset.univ.map f)/(P.card:ℝ) at hb
  have hmap : (Finset.univ : Finset (Fin P.card)).map f = P.map π.toEmbedding := remaining_eq_map I t ρ a π
  exact hb.trans_eq (congrArg (fun R => thresholdDeviation (· ≤ ·) (coreSize I t ρ) P.card R/(P.card:ℝ)) hmap)

theorem residualCDFError_nonneg (s : Fin (N I t ρ) → ℝ) (a : ℕ) (π : Equiv.Perm (Fin (N I t ρ))) :
    0 ≤ residualCDFError I t ρ s a π := by
  unfold residualCDFError
  exact div_nonneg ((abs_nonneg _).trans (thresholdDeviation_at _ _ _ _ 0)) (by positivity)

theorem residualCDFError_mean (a : ℕ) (ha : a < N I t ρ) :
    mean (fun π => residualCDFError I t ρ (coreSize I t ρ) a π) ≤ 9/Real.sqrt ((N I t ρ:ℝ)-a) := by
  let R := future I t ρ a
  let e : Equiv.Perm (Fin (N I t ρ)) ≃ Equiv.Perm (Fin (N I t ρ)) := ⟨Equiv.symm,Equiv.symm,Equiv.symm_symm,Equiv.symm_symm⟩
  let f (π : Equiv.Perm (Fin (N I t ρ))) := thresholdDeviation (· ≤ ·) (coreSize I t ρ) R.card (permutedSet π R)/(R.card:ℝ)
  have he : (fun π => residualCDFError I t ρ (coreSize I t ρ) a π) = fun π => f (e π) := by
    funext π
    have hπ : (e π).symm = π := Equiv.symm_symm π
    simp only [residualCDFError,f,permutedSet,hπ,R]
  rw [he,mean_comp e]
  have hr : 0 < R.card := by dsimp [R]; rw [future_card I t ρ a ha.le]; omega
  have hh := residual_normalized_deviation_mean (Nat.zero_lt_of_lt ha) hr R rfl (coreSize I t ρ) (· ≤ ·) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
  have hc : (R.card:ℝ) = (N I t ρ:ℝ)-a := by dsimp [R]; rw [future_card I t ρ a ha.le,Nat.cast_sub ha.le]
  change mean f ≤ 9/Real.sqrt (R.card:ℝ) at hh
  rwa [hc] at hh

end CoreCalendar
end
end BFAsymptotic
