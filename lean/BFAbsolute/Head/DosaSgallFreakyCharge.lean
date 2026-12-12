import BFAbsolute.Head.DosaSgall

namespace BFAbsolute.DosaSgall

private theorem bonus_ge_linear_below_third (a : ℝ) (h : a ≤ 1 / 3) :
    (3 / 5 : ℝ) * (a - 1 / 6) ≤ bonusFloor a := by
  unfold bonusFloor
  rw [min_eq_right (by linarith only [h])]
  exact le_max_right _ _

private theorem tenth_le_bonus_above_third (a : ℝ) (h : 1 / 3 ≤ a) : 1 / 10 ≤ bonusFloor a := by
  unfold bonusFloor
  rw [min_eq_left (by linarith only [h])]
  exact le_max_right _ _

/-- Appendix E.2, equation (1). The separated contributions are `0.9`
from the two-bin load estimate and `0.1` from the two bonus floors. The
negative terms are each `3Δ/5`. Their sum gives the stated `1−6Δ/5`. -/
theorem freaky_max_charge (Δ sG sF g₀ f₂ bonusG bonusF : ℝ) (hΔ : 0 ≤ Δ)
    (hp : 3 / 2 - Δ < sG + sF) (hitems : 1 / 2 - Δ < g₀ + f₂)
    (hG : bonusFloor g₀ ≤ bonusG) (hF : bonusFloor f₂ ≤ bonusF) :
    1 - (6 / 5) * Δ < (6 / 5) * max sG sF + bonusG + bonusF := by
  have hl : (9 / 10 : ℝ) - (3 / 5) * Δ < (6 / 5) * max sG sF := by
    linarith only [hp, le_max_left sG sF, le_max_right sG sF]
  have hb : (1 / 10 : ℝ) - (3 / 5) * Δ ≤ bonusG + bonusF := by
    by_cases hhiG : 1 / 3 ≤ g₀
    · linarith only [(tenth_le_bonus_above_third g₀ hhiG).trans hG, (bonusFloor_nonneg f₂).trans hF, hΔ]
    by_cases hhiF : 1 / 3 ≤ f₂
    · linarith only [(tenth_le_bonus_above_third f₂ hhiF).trans hF, (bonusFloor_nonneg g₀).trans hG, hΔ]
    · have h₁ := (bonus_ge_linear_below_third g₀ (le_of_not_ge hhiG)).trans hG
      have h₂ := (bonus_ge_linear_below_third f₂ (le_of_not_ge hhiF)).trans hF
      linarith only [h₁, h₂, hitems]
  linarith only [hl, hb]

/-- Appendix E.2, equation (2), using two distinct paid refusals by the
lighter of the G/F predecessor bins. A weak edge comparison suffices,
since `freaky_max_charge` already supplies strictness. -/
theorem freaky_min_charge (Δ sG sF a b bonusA bonusB : ℝ) (hΔ : 0 ≤ Δ)
    (hsG : 2 / 3 - Δ ≤ sG) (hsF : 2 / 3 ≤ sF)
    (ha : 1 < min sG sF + a) (hb : 1 < min sG sF + b)
    (hA : bonusFloor a ≤ bonusA) (hB : bonusFloor b ≤ bonusB) :
    1 - (6 / 5) * Δ ≤ (6 / 5) * min sG sF + bonusA + bonusB := by
  by_cases hmin : 2 / 3 ≤ min sG sF
  · have h := amortize_two (min sG sF) a b bonusA bonusB hmin ha hb hA hB
    linarith only [h, hΔ]
  · have hlo : 2 / 3 - Δ ≤ min sG sF := le_min hsG (by linarith only [hsF, hΔ])
    have ha' : 1 / 3 ≤ a := by linarith only [ha, not_le.mp hmin]
    have hb' : 1 / 3 ≤ b := by linarith only [hb, not_le.mp hmin]
    linarith only [hlo, (tenth_le_bonus_above_third a ha').trans hA, (tenth_le_bonus_above_third b hb').trans hB]

/-- The two E.2 charges and the retained bonus of f1 together pay the
spliced G/F edge pair. The actual quantity allocation is a premise of the
following cap theorem, so no reserved label is paid twice. -/
theorem freaky_splice_local_strict (Δ sG sF maxBonus minBonus : ℝ)
    (hmax : 1 - (6 / 5) * Δ < (6 / 5) * max sG sF + maxBonus)
    (hmin : 1 - (6 / 5) * Δ ≤ (6 / 5) * min sG sF + minBonus) :
    21 / 10 - (12 / 5) * Δ < (6 / 5) * (sG + sF) + maxBonus + minBonus + 1 / 10 := by
  rcases le_total sG sF with h | h
  · rw [max_eq_right h] at hmax
    rw [min_eq_left h] at hmin
    linarith only [hmax, hmin]
  · rw [max_eq_left h] at hmax
    rw [min_eq_right h] at hmin
    linarith only [hmax, hmin]

/-- E.2 final sum. `remaining` is the regular charge excluding the
specified edge; `localCharge` restores exactly the removed terms, the
reserved g0 bonus, and the freaky bin. The supplied outside compensation
uses the same Δ. -/
theorem cap_of_freaky_after_charges (b k r big high : ℕ) (Δ remaining localCharge H B W : ℝ)
    (hCount : b = r + 1 + big + high)
    (hRemain : (r : ℝ) - 6 / 5 ≤ remaining)
    (hLocal : 21 / 10 - 4 * Δ < localCharge)
    (hH : (high : ℝ) + 4 * Δ ≤ H) (hB : (big : ℝ) ≤ B)
    (hW : W = remaining + localCharge + H + B) (hOpt : W ≤ (17 / 10 : ℝ) * k) :
    b ≤ (17 * k) / 10 := by
  apply cap_of_strict_weight b k W _ hOpt
  have hb : (b : ℝ) = (r : ℝ) + 1 + (big : ℝ) + (high : ℝ) := by exact_mod_cast hCount
  linarith only [hb, hRemain, hLocal, hH, hB, hW]

end BFAbsolute.DosaSgall
