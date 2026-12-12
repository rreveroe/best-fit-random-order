import BFAbsolute.Head.DosaSgallSevenVolume

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- A violating integer count has at least a tenth of excess. -/
theorem excess_of_violates_cap (b k : ℕ) (h : ¬ b ≤ (17 * k) / 10) :
    (17 / 10 : ℝ) * k + 1 / 10 ≤ (b : ℝ) := by
  have hn : 17 * k + 1 ≤ 10 * b := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)] at h
    omega
  have hr : (17 : ℝ) * k + 1 ≤ 10 * (b : ℝ) := by exact_mod_cast hn
  linarith only [hr]

/-- Lemma 4.5(iii), volume accounting. `T` is any exceptional set containing
all H-bins and every bin with load below `2/3`; its size is at most `h+2`.
It is enlarged to two bins if needed before applying strict pair separation.
Thus the statement does not silently use the strict half-load bound on a
singleton. -/
theorem five_H_bins_of_two_light_others (I : Instance) (π : Order I)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (h : ℕ)
    (T : Finset (Fin (bins I π))) (hT : T.card ≤ h + 2)
    (hcover : ∀ b : Fin (bins I π), b ∉ T → (2 / 3 : ℝ) ≤ load (stateAfter I π I.n) b.val) : 5 ≤ h := by
  classical
  let L (b : Fin (bins I π)) := load (stateAfter I π I.n) b.val
  have hex := excess_of_violates_cap _ _ hbad
  have hk' : (7 : ℝ) ≤ opt I := by exact_mod_cast hk
  have hB : 2 ≤ bins I π := by
    by_contra! hb
    have hb' : (bins I π : ℝ) < 2 := by exact_mod_cast hb
    linarith only [hk', hex, hb']
  by_contra! hh
  obtain ⟨U, hTU, hU⟩ : ∃ U : Finset (Fin (bins I π)), T ⊆ U ∧ U.card = max 2 T.card := by
    have hn : max 2 T.card ≤ (Finset.univ : Finset (Fin (bins I π))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact max_le hB ((Finset.card_le_univ T).trans_eq (Fintype.card_fin _))
    obtain ⟨U, hTU, _, hU⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) (le_max_right _ _) hn
    exact ⟨U, hTU, hU⟩
  have hUle : U.card ≤ 6 := by rw [hU]; omega
  have hUlo : 2 ≤ U.card := by rw [hU]; exact le_max_left _ _
  have hu := sum_actual_load_gt_half_card I π U hUlo
  let V := Finset.univ \ U
  have hv : (2 / 3 : ℝ) * (V.card : ℝ) ≤ ∑ b ∈ V, L b := by
    have h := Finset.sum_le_sum (s := V) (fun b hb => hcover b (fun he => (Finset.mem_sdiff.mp hb).2 (hTU he)))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  have hCard : (V.card : ℝ) + (U.card : ℝ) = bins I π := by
    exact_mod_cast (show V.card + U.card = bins I π by
      simpa only [V, Finset.card_univ, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U))
  have hSum : (∑ b ∈ U, L b) + (∑ b ∈ V, L b) = volume I := by
    have h := Finset.sum_sdiff (s₁ := U) (s₂ := (Finset.univ : Finset (Fin (bins I π))))
      (Finset.subset_univ U) (f := L)
    rw [add_comm] at h
    exact h.trans (sum_all_final_loads I π)
  have hUReal : (U.card : ℝ) ≤ 6 := by exact_mod_cast hUle
  linarith only [hUReal, hCard, hSum, hu, hv, hk', hex, volume_le_opt I]

/-- When at most two bins are common, the big-class size and the combined
common/H half-load bound already rule out a violation for `opt≥7`. -/
theorem at_least_three_common_of_violation (b k common high big : ℕ) (V X Y : ℝ)
    (hk : 7 ≤ k) (hH : high ≤ k) (hBad : ¬ b ≤ (17 * k) / 10)
    (hCount : b = common + high + big)
    (hB : (5 / 6 : ℝ) * big ≤ X) (hCH : ((common : ℝ) + high) / 2 < Y)
    (hV : X + Y ≤ V) (hOpt : V ≤ k) : 3 ≤ common := by
  by_contra! h
  have hc : (common : ℝ) ≤ 2 := by exact_mod_cast (show common ≤ 2 by omega)
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hH' : (high : ℝ) ≤ k := by exact_mod_cast hH
  have he := excess_of_violates_cap b k hBad
  have hCount' : (b : ℝ) = (common : ℝ) + high + big := by exact_mod_cast hCount
  linarith only [hc, hk', hH', he, hCount', hB, hCH, hV, hOpt]

/-- The exact strict count conclusion of Lemma 4.5(iv), in the regular
case, from the genuine class-volume estimates. `τ` is the measured excess
parameter, not a guess at the residue. -/
theorem regular_count_of_class_volume (b k common high big : ℕ) (τ V S H B : ℝ)
    (hH : high ≤ k) (hCount : b = common + high + big)
    (hOver : (17 / 10 : ℝ) * k + τ / 10 ≤ b)
    (hB : (5 / 6 : ℝ) * big ≤ B) (hS : (2 / 3 : ℝ) * common < S)
    (hHF : (high : ℝ) / 2 ≤ H) (hVolume : S + H + B ≤ V) (hOpt : V ≤ k) :
    ((k : ℝ) + τ) / 2 < common := by
  have hH' : (high : ℝ) ≤ k := by exact_mod_cast hH
  have hCount' : (b : ℝ) = (common : ℝ) + high + big := by exact_mod_cast hCount
  linarith only [hH', hCount', hOver, hB, hS, hHF, hVolume, hOpt]

/-- Freaky case of Lemma 4.5(iv), using the actual two-bin strict gain
for `G,F` and at least three remaining common bins. The symbol `rest`
accounts only for common bins after removing this pair. -/
theorem freaky_regular_count_of_class_volume (b k regular high big : ℕ) (τ Δ V GF rest H B : ℝ)
    (hΔ : 0 ≤ Δ) (hHlo : 3 ≤ high) (hHhi : high ≤ k) (hCount : b = regular + 1 + high + big)
    (hOver : (17 / 10 : ℝ) * k + τ / 10 ≤ b)
    (hB : (5 / 6 : ℝ) * big ≤ B) (hPair : (3 / 2 : ℝ) - Δ < GF)
    (hRest : (2 / 3 : ℝ) * ((regular : ℝ) - 1) ≤ rest)
    (hHF : (high : ℝ) / 2 + ((high : ℝ) - 2) * Δ ≤ H)
    (hVolume : GF + rest + H + B ≤ V) (hOpt : V ≤ k) :
    ((k : ℝ) + τ) / 2 < regular := by
  have hlo : (3 : ℝ) ≤ high := by exact_mod_cast hHlo
  have hhi : (high : ℝ) ≤ k := by exact_mod_cast hHhi
  have hbonus : Δ ≤ ((high : ℝ) - 2) * Δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (high : ℝ) - 2 by linarith only [hlo]) hΔ
  have hCount' : (b : ℝ) = (regular : ℝ) + 1 + high + big := by exact_mod_cast hCount
  linarith only [hhi, hbonus, hCount', hOver, hB, hPair, hRest, hHF, hVolume, hOpt]

end BFAbsolute.DosaSgall
