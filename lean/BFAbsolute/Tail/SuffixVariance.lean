import BFAbsolute.Tail.SuffixPolicy

namespace BFAbsolute.Tail

open BFShared
open scoped BigOperators

noncomputable section

/-- The `H` in the frozen cell calculation, including the finite-population
correction and the division of the suffix weight by three. -/
def suffixVarianceUpper (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ :=
  let f := suffixFraction b i z
  f * signedSecondUpper b i z * (1 - (f - 2 / 149) / coreUpper i) / 9

namespace NearCell

variable {I : Instance} (e : NearCell I)

include e in
theorem core_card_gt_one (hk : 149 ≤ opt I) : 1 < (coreLabels I).card := by
  have hk' : (149 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_right (coreLower_ge e.band e.index) (Nat.cast_nonneg (opt I) : (0 : ℝ) ≤ (opt I : ℝ))
  have he : (1 : ℝ) < ((coreLabels I).card : ℝ) := by linarith only [e.core_lower, h, hk']
  exact_mod_cast he

theorem suffixLength_floor (hk : 149 ≤ opt I) :
    (suffixFraction e.band e.index e.regime - 2 / 149) * (opt I : ℝ) ≤ (e.suffixLength : ℝ) - 1 := by
  have h := Nat.lt_floor_add_one (suffixFraction e.band e.index e.regime * (opt I : ℝ))
  have hk' : (149 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
  change suffixFraction e.band e.index e.regime * (opt I : ℝ) < (e.suffixLength : ℝ) + 1 at h
  nlinarith only [h, hk']

/-- ABS-T-WEIGHT: mean and variance are computed on the original labelled
shuffle; a random guard or cut is not used to choose the suffix length. -/
theorem suffixWeight_variance (hk : 149 ≤ opt I) :
    permMean I (fun π => ((e.suffixWeight π - permMean I e.suffixWeight) / 3) ^ 2) ≤
      suffixVarianceUpper e.band e.index e.regime * (opt I : ℝ) := by
  let n : ℝ := (coreLabels I).card
  let s : ℝ := e.suffixLength
  let k : ℝ := opt I
  let f := suffixFraction e.band e.index e.regime
  let b := coreUpper e.index
  let v := popVar e.coreWeight
  let B := signedSecondUpper e.band e.index e.regime
  let c := (n - s) / (n - 1)
  let u := 1 - (f - 2 / 149) / b
  have hk' : 0 < k := by change (0 : ℝ) < (opt I : ℝ); exact_mod_cast (opt_spec I).1
  have hN : 1 < (Fintype.card (Core (I := I))) := by rw [Fintype.card_coe]; exact e.core_card_gt_one hk
  have hn : 1 < n := by change (1 : ℝ) < ((coreLabels I).card : ℝ); exact_mod_cast e.core_card_gt_one hk
  have hnp : 0 < n - 1 := sub_pos.mpr hn
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hsn : s ≤ n := by change (e.suffixLength : ℝ) ≤ ((coreLabels I).card : ℝ); exact_mod_cast e.suffixLength_le
  have hf : (79 / 160 : ℝ) ≤ f := (suffixFraction_bounds e.band e.index e.regime).1
  have hf0 : 0 ≤ f := (by norm_num : (0 : ℝ) ≤ 79 / 160).trans hf
  have hsf : s ≤ f * k := Nat.floor_le (mul_nonneg hf0 hk'.le)
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hsn) hnp.le
  have hv0 : 0 ≤ v := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hv : v ≤ B := e.coreWeight_var_le
  have hcu : c ≤ u := by
    change (n - s) / (n - 1) ≤ 1 - (f - 2 / 149) / b
    have he : (n - s) / (n - 1) = 1 - (s - 1) / (n - 1) := by
      rw [eq_sub_iff_add_eq, ← add_div]
      have he' : n - s + (s - 1) = n - 1 := by ring
      rw [he', div_self hnp.ne']
    rw [he]
    apply sub_le_sub_left
    apply (le_div_iff₀ hnp).mpr
    have hf' : 0 ≤ (f - 2 / 149) / b := div_nonneg (by linarith only [hf]) e.coreUpper_pos.le
    have hle : n - 1 ≤ b * k := by linarith only [e.core_upper]
    have hm := mul_le_mul_of_nonneg_left hle hf'
    rw [← mul_assoc, div_mul_cancel₀ _ e.coreUpper_pos.ne'] at hm
    exact hm.trans (e.suffixLength_floor hk)
  have hfactor : 0 ≤ u := hc0.trans hcu
  have hB : 0 ≤ B := hv0.trans hv
  let F (ρ : Equiv.Perm (Core (I := I))) := readSum e.suffixSlots e.coreWeight ρ
  rw [e.suffixWeight_mean]
  change permMean I (fun π => ((F (projectOrder I (coreLabels I) π) - s * popMean e.coreWeight) / 3) ^ 2) ≤ _
  rw [projectOrder_expect I (coreLabels I) (fun ρ => ((F ρ - s * popMean e.coreWeight) / 3) ^ 2)]
  simp only [div_pow]
  rw [← Finset.expect_div]
  have hvar := readSum_variance e.suffixSlots e.coreWeight hN
  rw [e.suffixSlots_card, Fintype.card_coe] at hvar
  change (𝔼 ρ : Equiv.Perm (Core (I := I)), (F ρ - s * popMean e.coreWeight) ^ 2) = s * c * v at hvar
  rw [hvar]
  have he : s * c * v ≤ f * k * u * B :=
    mul_le_mul (mul_le_mul hsf hcu hc0 (mul_nonneg hf0 hk'.le)) hv hv0 (mul_nonneg (mul_nonneg hf0 hk'.le) hfactor)
  have hh := div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 9)
  change s * c * v / (3 : ℝ) ^ 2 ≤ f * B * u / 9 * k
  calc
    _ = s * c * v / 9 := by norm_num
    _ ≤ f * k * u * B / 9 := hh
    _ = _ := by ring

end NearCell

end

end BFAbsolute.Tail
