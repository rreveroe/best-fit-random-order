import BFAsymptotic.ThresholdMaskOrder
import BFAsymptotic.WarmActualCoefficientDrift

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- The two endpoint deviations are used on the same residual set,
including when the band endpoints are chosen from the block head. -/
theorem band_fraction_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (x : A → ℝ) (y : B → ℝ) (u w δ E : ℝ) (h : u ≤ w)
    (hband : populationFraction (fun i => x i ≤ w)-populationFraction (fun i => x i ≤ u) ≤ δ)
    (he : ∀ t, |populationFraction (fun i => y i ≤ t)-populationFraction (fun i => x i ≤ t)| ≤ E) :
    populationFraction (fun i => u < y i ∧ y i ≤ w) ≤ δ+2*E := by
  let S := @Finset.filter B (fun i => y i ≤ w) (Classical.decPred _) Finset.univ
  let T := @Finset.filter B (fun i => y i ≤ u) (Classical.decPred _) Finset.univ
  let C := @Finset.filter B (fun i => u < y i ∧ y i ≤ w) (Classical.decPred _) Finset.univ
  have hn : T ⊆ S := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hi).2).trans h⟩
  have hc : C = S\T := by
    ext i
    simp only [C,S,T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,not_le,and_comm]
  have hm : (C.card:ℝ)+(T.card:ℝ) = S.card := by
    have HH : C.card+T.card = S.card := by rw [hc]; exact Finset.card_sdiff_add_card_eq_card hn
    exact_mod_cast HH
  have hf : populationFraction (fun i => u < y i ∧ y i ≤ w) =
      populationFraction (fun i => y i ≤ w)-populationFraction (fun i => y i ≤ u) := by
    change (C.card:ℝ)/Fintype.card B = (S.card:ℝ)/Fintype.card B-(T.card:ℝ)/Fintype.card B
    rw [← sub_div]
    congr 1
    linarith only [hm]
  rw [hf]
  linarith only [hband,(abs_le.mp (he u)).1,(abs_le.mp (he w)).2]

/-- Expected number of band positions in a fresh block of an already
fixed residual stock. All positions are sampled without replacement;
this consumes only the one-position marginal, not independent marks. -/
theorem remaining_band_mean {r h : ℕ} (hh : h ≤ r) (a : Fin r → ℝ) (u w : ℝ) :
    (permLaw r).average (prefixDemand hh (fun i => u < a i ∧ a i ≤ w)) =
      (h:ℝ)*populationFraction (fun i => u < a i ∧ a i ≤ w) := prefix_demand_mean hh _

/-- One residual band debit at a deterministic calendar position. The
frequency error is uniform across thresholds, so u,w can come from
head data without changing the residual deviation statistic. -/
theorem residual_band_debit {A : Type*} [Fintype A] [Nonempty A] {r h : ℕ}
    (hr : 0 < r) (hh : h ≤ r) (x : A → ℝ) (y : Fin r → ℝ) (u w δ E : ℝ) (huw : u ≤ w)
    (hb : populationFraction (fun i => x i ≤ w)-populationFraction (fun i => x i ≤ u) ≤ δ)
    (he : ∀ t, |populationFraction (fun i => y i ≤ t)-populationFraction (fun i => x i ≤ t)| ≤ E) :
    2*(permLaw r).average (prefixDemand hh (fun i => u < y i ∧ y i ≤ w)) ≤ 2*(h:ℝ)*(δ+2*E) := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  rw [remaining_band_mean hh y u w,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (band_fraction_le x y u w δ E huw hb he) (by positivity)

end
end BFAsymptotic
