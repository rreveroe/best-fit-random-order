import BFAsymptotic.WarmCDFTransfer
import BFAsymptotic.WarmResidualSum
import BFAsymptotic.WarmFullBlockMean

namespace BFAsymptotic.WarmSampling
open WarmClock
open scoped Classical

noncomputable section

private theorem threshold_bdd {m : ℕ} (r : ℕ) (R : Finset (Fin m)) (score : Fin m → ℝ)
    (cut : ℝ → ℝ → Prop) : BddAbove (Set.range fun z : ℝ =>
      |((R.filter (fun i => cut (score i) z)).card:ℝ) -
        ((Finset.univ.filter fun i : Fin m => cut (score i) z).card:ℝ)*((r:ℝ)/m)|) := by
  refine ⟨(R.card:ℝ)+(m:ℝ)*((r:ℝ)/m),?_⟩
  rintro _ ⟨z,rfl⟩
  have ha : (((R.filter (fun i => cut (score i) z)).card:ℕ):ℝ) ≤ R.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hb : (((Finset.univ.filter fun i : Fin m => cut (score i) z).card:ℕ):ℝ) ≤ m := by
    exact_mod_cast (show (Finset.univ.filter fun i : Fin m => cut (score i) z).card ≤ m from by simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => cut (score i) z))
  exact (abs_sub _ _).trans (add_le_add (by simpa using ha) (by
    rw [abs_of_nonneg (by positivity : 0 ≤ (((Finset.univ.filter fun i : Fin m => cut (score i) z).card:ℕ):ℝ)*((r:ℝ)/m))]
    exact mul_le_mul_of_nonneg_right hb (by positivity)))

theorem thresholdDeviation_at {m : ℕ} (r : ℕ) (R : Finset (Fin m)) (score : Fin m → ℝ)
    (cut : ℝ → ℝ → Prop) (z : ℝ) :
    |((R.filter (fun i => cut (score i) z)).card:ℝ) -
        ((Finset.univ.filter fun i : Fin m => cut (score i) z).card:ℝ)*((r:ℝ)/m)| ≤
      thresholdDeviation cut score r R := le_csSup (threshold_bdd r R score cut) ⟨z,rfl⟩

private theorem deviation_nonneg {m : ℕ} (r : ℕ) (R : Finset (Fin m)) (score : Fin m → ℝ)
    (cut : ℝ → ℝ → Prop) : 0 ≤ thresholdDeviation cut score r R :=
  (abs_nonneg _).trans (thresholdDeviation_at r R score cut 0)

private theorem map_filtered_card {m r : ℕ} (e : Fin r ↪ Fin m) (P : Fin m → Prop) :
    ((Finset.univ.map e).filter P).card = (Finset.univ.filter fun i => P (e i)).card := by
  have hh : (Finset.univ.map e).filter P = (Finset.univ.filter fun i => P (e i)).map e := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩
  rw [hh,Finset.card_map]

private theorem pop_error_from_rank {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (e : Fin r ↪ Fin m)
    (score : Fin m → ℝ) (cut : ℝ → ℝ → Prop) (z : ℝ) :
    |populationFraction (fun i => cut (score (e i)) z)-populationFraction (fun i => cut (score i) z)| ≤
      thresholdDeviation cut score r (Finset.univ.map e)/(r:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have H := thresholdDeviation_at r (Finset.univ.map e) score cut z
  rw [map_filtered_card] at H
  unfold populationFraction
  simp only [Fintype.card_fin]
  apply (le_div_iff₀ hr').2
  have he (a b : ℝ) : |a/(r:ℝ)-b/m| * (r:ℝ) = |a-b*((r:ℝ)/m)| := by
    calc
      _ = |(a/(r:ℝ)-b/m)*(r:ℝ)| := by rw [abs_mul,abs_of_pos hr']
      _ = _ := by
        congr 1
        field_simp [hr'.ne',hm']
  exact (he _ _).le.trans H

/-- Ordinary and unreserved threshold scores on the full label set,
using a sentinel outside the only thresholds needed by the comparison. -/
def smallSentinel {m : ℕ} (size : Fin m → ℝ) (keep : Fin m → Prop) (i : Fin m) : ℝ :=
  if size i ≤ 1/2 ∧ keep i then size i else 2

private theorem threshold_capped {m : ℕ} (size : Fin m → ℝ) (keep : Fin m → Prop) (z : ℝ) (i : Fin m) :
    (smallSentinel size keep i < min z 1 ↔ size i ≤ 1/2 ∧ keep i ∧ size i < z) ∧
    (smallSentinel size keep i ≤ min z 1 ↔ size i ≤ 1/2 ∧ keep i ∧ size i ≤ z) := by
  by_cases H : size i ≤ 1/2 ∧ keep i
  · unfold smallSentinel
    rw [if_pos H]
    simp only [H.1,H.2,true_and,lt_min_iff,le_min_iff]
    constructor <;> constructor <;> intro hh
    · exact hh.1
    · exact ⟨hh,by linarith only [H.1]⟩
    · exact hh.1
    · exact ⟨hh,by linarith only [H.1]⟩
  · have ht : min z 1 < (2:ℝ) := (min_le_right z 1).trans_lt (by norm_num)
    simp only [smallSentinel,if_neg H,not_lt_of_gt ht,not_le_of_gt ht,false_iff]
    exact ⟨fun hh => H ⟨hh.1,hh.2.1⟩,fun hh => H ⟨hh.1,hh.2.1⟩⟩

private theorem fraction_small_mul {B : Type*} [Fintype B] {S : B → Prop} [Nonempty {x // S x}]
    (Q : B → Prop) :
    populationFraction S * populationFraction (fun x : {a // S a} => Q x.val) = populationFraction (fun x => S x ∧ Q x) := by
  have hc : Fintype.card {a // S a} = ((Finset.univ : Finset B).filter S).card := Fintype.card_subtype _
  have h₀ : (Fintype.card {a // S a}:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hf : (((Finset.univ : Finset {a // S a}).filter (fun x => Q x.val)).card) =
      ((Finset.univ : Finset B).filter (fun x => S x ∧ Q x)).card := by
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr {
      toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold populationFraction
  rw [← hc,hf]
  field_simp [h₀]
  apply congrArg (fun S : Finset B => (S.card:ℝ)/(Fintype.card B:ℝ))
  ext a
  simp

def actualResidualDrift {m r : ℕ} (R : Finset (Fin m)) (size : Fin m → ℝ) (reserved : Finset (Fin m)) : ℝ :=
  6*(thresholdDeviation (· ≤ ·) (smallSentinel size (fun _ => True)) r R/(r:ℝ))+
  2*(thresholdDeviation (· < ·) (smallSentinel size (fun i => i ∉ reserved)) r R/(r:ℝ))

set_option maxHeartbeats 900000 in
/-- Move the actual two residual sub-CDF errors to the original clipped
coefficient. All divisions in the final bound are by r, not by the
number of small labels. -/
theorem actual_residual_coefficient_drift {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (label : Fin r ↪ Fin m)
    (size : Fin m → ℝ) (reserved : Finset (Fin m)) :
    let pr := populationFraction (fun i => size (label i) ≤ 1/2)
    pr*|residualBlockKappa size label reserved-residualBlockKappa size (id : Fin m → Fin m) reserved| ≤
      actualResidualDrift (r := r) (Finset.univ.map label) size reserved := by
  dsimp only
  let pr := populationFraction (fun i => size (label i) ≤ 1/2)
  let p := populationFraction (fun i => size i ≤ 1/2)
  let R := Finset.univ.map label
  let E := thresholdDeviation (· ≤ ·) (smallSentinel size (fun _ => True)) r R/(r:ℝ)
  let E' := thresholdDeviation (· < ·) (smallSentinel size (fun i => i ∉ reserved)) r R/(r:ℝ)
  have hE : 0 ≤ E := div_nonneg (deviation_nonneg ..) (by positivity)
  have hE' : 0 ≤ E' := div_nonneg (deviation_nonneg ..) (by positivity)
  change pr*|_| ≤ 6*E+2*E'
  by_cases hs : Nonempty (SampleSmall size label)
  · letI : Nonempty (SampleSmall size label) := hs
    letI : Nonempty {i : Fin m // size i ≤ 1/2} := by
      obtain ⟨a⟩ := hs
      exact ⟨⟨label a.val,a.property⟩⟩
    letI : Nonempty (SampleSmall size (id : Fin m → Fin m)) := by
      change Nonempty {i : Fin m // size i ≤ 1/2}
      assumption
    let q := uniformLaw (SampleSmall size label)
    let p0 := uniformLaw {i : Fin m // size i ≤ 1/2}
    let sr (a : SampleSmall size label) := size (label a.val)
    let st (a : {i : Fin m // size i ≤ 1/2}) := size a.val
    let mr (a : SampleSmall size label) := label a.val ∈ reserved
    let mt (a : {i : Fin m // size i ≤ 1/2}) := a.val ∈ reserved
    have hC (z : ℝ) : |pr*cdf q sr z-p*cdf p0 st z| ≤ E := by
      unfold cdf
      rw [uniform_mass_fraction,uniform_mass_fraction]
      dsimp only [pr,p,sr,st]
      rw [fraction_small_mul (S := fun i => size (label i) ≤ 1/2) (fun i => size (label i) ≤ z),
        fraction_small_mul (S := fun i => size i ≤ 1/2) (fun i => size i ≤ z)]
      have h₁ : (fun i => size (label i) ≤ 1/2 ∧ size (label i) ≤ z) =
          fun i => smallSentinel size (fun _ => True) (label i) ≤ min z 1 := by
        funext i
        exact propext (by simpa only [true_and] using ((threshold_capped size (fun _ => True) z (label i)).2).symm)
      have h₂ : (fun i => size i ≤ 1/2 ∧ size i ≤ z) = fun i => smallSentinel size (fun _ => True) i ≤ min z 1 := by
        funext i
        exact propext (by simpa only [true_and] using ((threshold_capped size (fun _ => True) z i).2).symm)
      change |populationFraction (fun i => size (label i) ≤ 1/2 ∧ size (label i) ≤ z)-
        populationFraction (fun i => size i ≤ 1/2 ∧ size i ≤ z)| ≤ E
      rw [h₁,h₂]
      exact pop_error_from_rank hm hr label _ _ _
    have hU (z : ℝ) : |pr*lowerSubCDF q sr mr z-p*lowerSubCDF p0 st mt z| ≤ E' := by
      unfold lowerSubCDF
      rw [uniform_mass_fraction,uniform_mass_fraction]
      dsimp only [pr,p,sr,st,mr,mt]
      rw [fraction_small_mul (S := fun i => size (label i) ≤ 1/2) (fun i => label i ∉ reserved ∧ size (label i) < z),
        fraction_small_mul (S := fun i => size i ≤ 1/2) (fun i => i ∉ reserved ∧ size i < z)]
      have h₁ : (fun i => size (label i) ≤ 1/2 ∧ label i ∉ reserved ∧ size (label i) < z) =
          fun i => smallSentinel size (fun i => i ∉ reserved) (label i) < min z 1 := by
        funext i; exact propext ((threshold_capped size (fun i => i ∉ reserved) z (label i)).1.symm)
      have h₂ : (fun i => size i ≤ 1/2 ∧ i ∉ reserved ∧ size i < z) =
          fun i => smallSentinel size (fun i => i ∉ reserved) i < min z 1 := by
        funext i; exact propext ((threshold_capped size (fun i => i ∉ reserved) z i).1.symm)
      change |populationFraction (fun i => size (label i) ≤ 1/2 ∧ label i ∉ reserved ∧ size (label i) < z)-
        populationFraction (fun i => size i ≤ 1/2 ∧ i ∉ reserved ∧ size i < z)| ≤ E'
      rw [h₁,h₂]
      exact pop_error_from_rank hm hr label _ _ _
    have hp : |pr-p| ≤ E := by
      have he (i : Fin m) : size i ≤ 1/2 ↔ smallSentinel size (fun _ => True) i ≤ 1/2 := by
        unfold smallSentinel
        by_cases h : size i ≤ 1/2
        · rw [if_pos ⟨h,trivial⟩]
        · rw [if_neg (fun hh => h hh.1)]
          norm_num [h]
      have ha : (fun i => size (label i) ≤ 1/2) = fun i => smallSentinel size (fun _ => True) (label i) ≤ 1/2 :=
        funext fun i => propext (he (label i))
      have hb : (fun i => size i ≤ 1/2) = fun i => smallSentinel size (fun _ => True) i ≤ 1/2 :=
        funext fun i => propext (he i)
      unfold pr p
      rw [ha,hb]
      exact pop_error_from_rank hm hr label _ _ _
    have ht := warm_weighted_kappa_error q p0 sr st mr mt pr p E E' (fraction_bounds _).1 hE hE' hC hU
    change pr*|lawKappa (uniformLaw _) sr mr-lawKappa (uniformLaw _) st mt| ≤ _ at ht
    rw [uniform_law_kappa,uniform_law_kappa] at ht
    exact ht.trans (by linarith only [hp])
  · have hn : ∀ i : Fin r, ¬ size (label i) ≤ 1/2 := fun i hi => hs ⟨⟨i,hi⟩⟩
    have h0 : pr = 0 := by
      unfold pr populationFraction
      rw [Finset.filter_false_of_mem (fun a _ => hn a)]
      simp
    rw [h0,zero_mul]
    positivity

/-- Unconditional residual drift for a deterministic number of unseen
ranks. Both threshold errors are evaluated on the same subset. -/
theorem actual_residual_drift_mean {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (P : Finset (Fin m)) (hc : P.card = r) (size : Fin m → ℝ) (reserved : Finset (Fin m)) :
    mean (fun π : Equiv.Perm (Fin m) => actualResidualDrift (r := r) (permutedSet π P) size reserved) ≤
      72/Real.sqrt (r:ℝ) := by
  let E (π : Equiv.Perm (Fin m)) := thresholdDeviation (· ≤ ·) (smallSentinel size (fun _ => True)) r (permutedSet π P)/(r:ℝ)
  let E' (π : Equiv.Perm (Fin m)) := thresholdDeviation (· < ·) (smallSentinel size (fun i => i ∉ reserved)) r (permutedSet π P)/(r:ℝ)
  have hE : mean E ≤ 9/Real.sqrt (r:ℝ) :=
    residual_normalized_deviation_mean hm hr P hc _ (· ≤ ·) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
  have hE' : mean E' ≤ 9/Real.sqrt (r:ℝ) :=
    residual_normalized_deviation_mean hm hr P hc _ (· < ·) (fun _ _ _ h₁ h₂ => h₁.trans_lt h₂)
  change mean (fun π => 6*E π+2*E' π) ≤ _
  have h : mean (fun π => 6*E π+2*E' π) = 6*mean E+2*mean E' := by
    unfold mean
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc]
  rw [h]
  have he : 72/Real.sqrt (r:ℝ) = 8*(9/Real.sqrt (r:ℝ)) := by ring
  rw [he]
  linarith only [hE,hE']

end
end BFAsymptotic.WarmSampling
