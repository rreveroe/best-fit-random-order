import BFAbsolute.Tail.VolumePopulation
import BFAbsolute.Tail.UniformProjection

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

/-- Suffix policy used at the frozen threshold; it is entirely pre-shuffle. -/
def suffixFraction (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ := (79 / 100) / signedMeanUpper b i z

theorem coreLower_ge (b : DeficitBand) (i : Fin 1000) : (19 / 10 : ℝ) ≤ coreLower b i := by
  have hc : b.cap ≤ 17 / 1000 := by cases b <;> norm_num [DeficitBand.cap, DeficitBand.ends]
  exact (by linarith only [hc] : (19 / 10 : ℝ) ≤ 2 * (1 - 2 * b.cap)).trans (le_max_left _ _)

private theorem cell_bounds (b : DeficitBand) (i : Fin 1000) : 0 ≤ cellLower i ∧ cellLower i ≤ cellUpper i ∧ cellUpper i ≤ 1 ∧ 0 ≤ b.cap := by
  have hi : (i.val : ℝ) < 1000 := by exact_mod_cast i.isLt
  have hi' : (i.val : ℝ) ≤ 999 := by exact_mod_cast (show i.val ≤ 999 by omega)
  refine ⟨by unfold cellLower; positivity, by unfold cellLower cellUpper; linarith, ?_, ?_⟩
  · unfold cellUpper; linarith only [hi']
  · cases b <;> norm_num [DeficitBand.cap, DeficitBand.ends]

theorem signedMean_bounds (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (2 / 3 : ℝ) ≤ signedMeanUpper b i z ∧ signedMeanUpper b i z ≤ 8 / 5 := by
  classical
  obtain ⟨h₀, h₁, h₂, hc⟩ := cell_bounds b i
  have hL₀ : cellLower i ≤ largeUpper b i := by
    unfold largeUpper
    exact le_min (h₁.trans h₂) (by linarith only [h₁, hc])
  have hL₁ : largeUpper b i ≤ 1 := min_le_left _ _
  have hm : (0 : ℝ) ≤ highLargeLower i z ∧ highLargeLower i z ≤ (3 / 5) * cellLower i := by
    unfold highLargeLower
    split <;> exact ⟨by positivity, by linarith only [h₀]⟩
  have ht : (0 : ℝ) ≤ cellTripleLower b i z ∧ cellTripleLower b i z ≤ 1 := by
    unfold cellTripleLower
    split
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨le_max_right _ _, max_le (by linarith only [h₀, h₁, hc]) (by norm_num)⟩
  let d := signedNumerator b i z
  have hdl : -(2 / 3 : ℝ) ≤ d := by dsimp only [d, signedNumerator]; linarith only [hL₀, hm.2, ht.2, h₀]
  have hdu : d ≤ 1 := by dsimp only [d, signedNumerator]; linarith only [hL₁, hm.1, ht.1]
  have hlo : 0 < coreLower b i := (by norm_num : (0 : ℝ) < 19 / 10).trans_le (coreLower_ge b i)
  have hhi : (2 : ℝ) ≤ coreUpper i := by unfold coreUpper; linarith only [h₁, h₂]
  have hhi' : 0 < coreUpper i := (by norm_num : (0 : ℝ) < 2).trans_le hhi
  change 2 / 3 ≤ 1 + d / (if 0 ≤ d then coreLower b i else coreUpper i) ∧
    1 + d / (if 0 ≤ d then coreLower b i else coreUpper i) ≤ 8 / 5
  by_cases hd : 0 ≤ d
  · rw [if_pos hd]
    have hU : d / coreLower b i ≤ 3 / 5 := (div_le_iff₀ hlo).mpr (by linarith only [hdu, coreLower_ge b i])
    exact ⟨by linarith only [div_nonneg hd hlo.le], by linarith only [hU]⟩
  · rw [if_neg hd]
    have hD : -(1 / 3 : ℝ) ≤ d / coreUpper i := (le_div_iff₀ hhi').mpr (by linarith only [hhi, hdl])
    have hN : d / coreUpper i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) hhi'.le
    exact ⟨by linarith only [hD], by linarith only [hN]⟩

theorem suffixFraction_bounds (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (79 / 160 : ℝ) ≤ suffixFraction b i z ∧ suffixFraction b i z ≤ coreLower b i := by
  have hm := signedMean_bounds b i z
  have hp : 0 < signedMeanUpper b i z := (by norm_num : (0 : ℝ) < 2 / 3).trans_le hm.1
  unfold suffixFraction
  refine ⟨(le_div_iff₀ hp).mpr (by linarith only [hm.2]), ?_⟩
  have h : (79 / 100 : ℝ) / signedMeanUpper b i z ≤ (79 / 100) / (2 / 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm.1
  exact h.trans (by linarith only [coreLower_ge b i])

namespace NearCell

variable {I : Instance} (e : NearCell I)

def suffixLength : ℕ := ⌊suffixFraction e.band e.index e.regime * (opt I : ℝ)⌋₊

theorem suffixLength_le : e.suffixLength ≤ (coreLabels I).card := by
  unfold suffixLength
  apply Nat.floor_le_of_le
  exact (mul_le_mul_of_nonneg_right (suffixFraction_bounds e.band e.index e.regime).2 (Nat.cast_nonneg _)).trans e.core_lower

private def suffixSlotEmbed : Fin e.suffixLength ↪ Core (I := I) :=
  (Fin.natAddEmb ((coreLabels I).card - e.suffixLength)).trans
    ((finCongr (Nat.sub_add_cancel e.suffixLength_le)).trans (coreLabels I).equivFin.symm).toEmbedding

/-- Precisely the last `s` slots of the projected word, independently of its contents. -/
def suffixSlots : Finset (Core (I := I)) := Finset.univ.map e.suffixSlotEmbed

@[simp] theorem suffixSlots_card : e.suffixSlots.card = e.suffixLength := by
  simp [suffixSlots]

def suffixWeight (π : Order I) : ℝ := readSum e.suffixSlots e.coreWeight (projectOrder I (coreLabels I) π)

theorem suffixWeight_mean : permMean I e.suffixWeight = (e.suffixLength : ℝ) * popMean e.coreWeight := by
  unfold suffixWeight
  rw [projectOrder_expect, readSum_mean, suffixSlots_card]

/-- ABS-T-WEIGHT: the unconditional mean of the signed suffix weight. -/
theorem suffixWeight_mean_le : permMean I e.suffixWeight ≤ (79 / 100) * (opt I : ℝ) := by
  have hm := signedMean_bounds e.band e.index e.regime
  have hp : 0 < signedMeanUpper e.band e.index e.regime := by linarith only [hm.1]
  have hfrac : 0 ≤ suffixFraction e.band e.index e.regime := (by norm_num : (0 : ℝ) ≤ 79 / 160).trans
    (suffixFraction_bounds e.band e.index e.regime).1
  have hl : (e.suffixLength : ℝ) ≤ suffixFraction e.band e.index e.regime * (opt I : ℝ) :=
    Nat.floor_le (mul_nonneg hfrac (Nat.cast_nonneg _))
  rw [e.suffixWeight_mean]
  calc
    _ ≤ (e.suffixLength : ℝ) * signedMeanUpper e.band e.index e.regime :=
      mul_le_mul_of_nonneg_left e.coreWeight_mean_le (Nat.cast_nonneg _)
    _ ≤ (suffixFraction e.band e.index e.regime * (opt I : ℝ)) * signedMeanUpper e.band e.index e.regime :=
      mul_le_mul_of_nonneg_right hl hp.le
    _ = _ := by
      unfold suffixFraction
      rw [mul_right_comm, div_mul_cancel₀ _ hp.ne']

end NearCell

end

end BFAbsolute.Tail
