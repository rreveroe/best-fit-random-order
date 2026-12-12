import BFAbsolute.Tail.ScoreSwap
import BFAbsolute.Tail.SwapPoincare

namespace BFAbsolute.Tail

open BFShared
open scoped BigOperators

noncomputable section

private theorem expected_swap_sq {A : Type*} [Fintype A] [DecidableEq A]
    (F : Equiv.Perm A → ℝ) (i j : A) :
    (𝔼 π, (F π - F ((Equiv.swap i j).trans π)) ^ 2) =
      2 * (𝔼 π, max (F π - F ((Equiv.swap i j).trans π)) 0 ^ 2) := by
  let s := Equiv.swap i j
  let d := fun π : Equiv.Perm A => F π - F (s.trans π)
  have hinv (π : Equiv.Perm A) : s.trans (s.trans π) = π := by
    rw [← Equiv.trans_assoc, show s.trans s = Equiv.refl A from Equiv.swap_swap _ _, Equiv.refl_trans]
  have hs : (𝔼 π, max (-d π) 0 ^ 2) = 𝔼 π, max (d π) 0 ^ 2 := by
    apply Fintype.expect_equiv (Equiv.mulRight s)
    intro π
    change max (-d π) 0 ^ 2 = max (d (s.trans π)) 0 ^ 2
    dsimp only [d]
    rw [hinv, neg_sub]
  have hd (π : Equiv.Perm A) : d π ^ 2 = max (d π) 0 ^ 2 + max (-d π) 0 ^ 2 := by
    rcases le_total (d π) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  change (𝔼 π, d π ^ 2) = 2 * (𝔼 π, max (d π) 0 ^ 2)
  simp only [hd, Finset.expect_add_distrib, hs, two_mul]

/-- The scaled-score variance coefficient at the frozen endpoint 149. -/
def scoreVarianceUpper (b : DeficitBand) (i : Fin 1000) (a : ℝ) : ℝ :=
  (4 * a + 16 * a ^ 2 / coreLower b i) / (1 - 16 / (nLower149 b i : ℝ))

namespace NearCell

variable {I : Instance} (e : NearCell I)

private theorem coreScoreCredit_variance_moments [Nonempty (Core (I := I))]
    (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    let F := e.coreScoreCredit c
    let μ := 𝔼 ρ, F ρ
    (𝔼 ρ, (F ρ - μ) ^ 2) ≤ 4 * μ + 16 * (𝔼 ρ, F ρ ^ 2) / (Fintype.card (Core (I := I)) : ℝ) := by
  classical
  let F := e.coreScoreCredit c
  let N : ℝ := Fintype.card (Core (I := I))
  let D (i j : Core (I := I)) (ρ : Equiv.Perm (Core (I := I))) :=
    max (F ρ - F ((Equiv.swap i j).trans ρ)) 0 ^ 2
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card (Core (I := I))
    exact_mod_cast Fintype.card_pos (α := Core (I := I))
  have hs (i j : Core (I := I)) :
      (𝔼 ρ, (F ρ - F ((Equiv.swap i j).trans ρ)) ^ 2) = 2 * (𝔼 ρ, D i j ρ) :=
    expected_swap_sq F i j
  have hp := permutation_poincare_ordered F
  simp_rw [hs, ← Finset.mul_sum] at hp
  have hbound : (∑ i, ∑ j, (𝔼 ρ, D i j ρ)) ≤ 8 * N * (𝔼 ρ, F ρ) + 32 * (𝔼 ρ, F ρ ^ 2) := by
    calc
      _ = ∑ i : Core (I := I), (𝔼 ρ, ∑ j : Core (I := I), D i j ρ) :=
        Finset.sum_congr rfl fun i _ => (Finset.expect_sum_comm _ _ (fun ρ j => D i j ρ)).symm
      _ = (𝔼 ρ, ∑ i : Core (I := I), ∑ j : Core (I := I), D i j ρ) :=
        (Finset.expect_sum_comm _ _ (fun ρ i => ∑ j : Core (I := I), D i j ρ)).symm
      _ ≤ _ := by
        rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
        exact Finset.expect_le_expect fun ρ _ => e.coreScoreCredit_swap_bound c hc₀ hc₁ ρ
  change (𝔼 ρ, (F ρ - (𝔼 τ, F τ)) ^ 2) ≤ _
  calc
    _ ≤ 2 * (∑ i, ∑ j, (𝔼 ρ, D i j ρ)) / (4 * N) := hp
    _ ≤ 2 * (8 * N * (𝔼 ρ, F ρ) + 32 * (𝔼 ρ, F ρ ^ 2)) / (4 * N) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num)) (by positivity)
    _ = _ := by field_simp [hN.ne']; ring

/-- ABS-T-SWAP: the actual deterministically scaled suffix score has the
frozen cell variance bound on the original shuffle, without conditioning. -/
theorem score_variance (hk : 149 ≤ opt I) {a : ℝ} (ha : 0 ≤ a)
    (hmean : a * (opt I : ℝ) ≤ e.meanScore) :
    permMean I (fun π => (e.scaledScore a π - a * (opt I : ℝ)) ^ 2) ≤
      scoreVarianceUpper e.band e.index a * (opt I : ℝ) := by
  classical
  let k : ℝ := opt I
  let g := coreLower e.band e.index
  let n₀ : ℝ := nLower149 e.band e.index
  let N : ℝ := Fintype.card (Core (I := I))
  let c := e.scaleCredit a
  let F := e.coreScoreCredit c
  let M := a * k
  let V := 𝔼 ρ, (F ρ - M) ^ 2
  have hk₀ : 0 < k := by change (0 : ℝ) < (opt I : ℝ); exact_mod_cast (opt_spec I).1
  have hg₀ : 0 < g := e.core_lower_pos
  have hn₀ : 16 < n₀ := by
    change (16 : ℝ) < (nLower149 e.band e.index : ℝ)
    exact_mod_cast (show 16 < nLower149 e.band e.index from (by decide : 16 < 283).trans_le (nLower149_ge _ _))
  have hnN : n₀ ≤ N := by
    change (nLower149 e.band e.index : ℝ) ≤ (Fintype.card (Core (I := I)) : ℝ)
    rw [Fintype.card_coe]
    exact_mod_cast e.nLower149_le_core hk
  have hgN : g * k ≤ N := by
    change _ ≤ (Fintype.card (Core (I := I)) : ℝ)
    rw [Fintype.card_coe]
    exact e.core_lower
  have hN : 0 < N := (by norm_num : (0 : ℝ) < 16).trans (hn₀.trans_le hnN)
  haveI : Nonempty (Core (I := I)) := Fintype.card_pos_iff.mp (by dsimp only [N] at hN; exact_mod_cast hN)
  have hM : (𝔼 ρ, F ρ) = M := by
    have hm := e.scaledScore_mean ha hmean
    rw [← projectOrder_expect I (coreLabels I) F]
    simpa only [F, c, ← e.scaledScore_eq_coreScoreCredit] using hm
  have hproj : permMean I (fun π => (e.scaledScore a π - M) ^ 2) = V := by
    simp_rw [e.scaledScore_eq_coreScoreCredit]
    exact projectOrder_expect I (coreLabels I) (fun ρ => (F ρ - M) ^ 2)
  have hsecond : (𝔼 ρ, F ρ ^ 2) = V + M ^ 2 := by
    have hcent : (𝔼 ρ, (F ρ - M)) = 0 := by rw [Finset.expect_sub_distrib, Fintype.expect_const, hM, sub_self]
    have hsq (ρ) : F ρ ^ 2 = (F ρ - M) ^ 2 + (2 * M) * (F ρ - M) + M ^ 2 := by ring
    simp only [hsq, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const, hcent, mul_zero, add_zero, V]
  obtain ⟨hc₀, hc₁⟩ := e.scaleCredit_bounds ha hmean
  have hv := e.coreScoreCredit_variance_moments c hc₀ hc₁
  dsimp only at hv
  change (𝔼 ρ, (F ρ - (𝔼 τ, F τ)) ^ 2) ≤ 4 * (𝔼 ρ, F ρ) + 16 * (𝔼 ρ, F ρ ^ 2) / N at hv
  rw [hM, hsecond] at hv
  change V ≤ 4 * M + 16 * (V + M ^ 2) / N at hv
  have hv₀ : 0 ≤ V := Finset.expect_nonneg fun ρ _ => sq_nonneg _
  have hvrem : (1 - 16 / N) * V ≤ 4 * M + 16 * M ^ 2 / N := by
    calc
      (1 - 16 / N) * V = V - 16 * V / N := by ring
      _ ≤ (4 * M + 16 * (V + M ^ 2) / N) - 16 * V / N := sub_le_sub_right hv _
      _ = _ := by ring
  have hden : 0 < 1 - 16 / n₀ := sub_pos.mpr ((div_lt_one (by linarith only [hn₀])).mpr hn₀)
  have hfactor : 1 - 16 / n₀ ≤ 1 - 16 / N := by
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hn₀]) hnN) _
  have hquad : 16 * M ^ 2 / N ≤ (16 * a ^ 2 / g) * k := by
    calc
      _ ≤ 16 * M ^ 2 / (g * k) := div_le_div_of_nonneg_left (by positivity) (mul_pos hg₀ hk₀) hgN
      _ = _ := by dsimp only [M]; field_simp [hg₀.ne', hk₀.ne']
  change permMean I (fun π => (e.scaledScore a π - M) ^ 2) ≤ _
  rw [hproj]
  change V ≤ ((4 * a + 16 * a ^ 2 / g) / (1 - 16 / n₀)) * k
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm V]
  calc
    _ ≤ (1 - 16 / N) * V := mul_le_mul_of_nonneg_right hfactor hv₀
    _ ≤ 4 * M + 16 * M ^ 2 / N := hvrem
    _ ≤ 4 * M + (16 * a ^ 2 / g) * k := add_le_add_left hquad _
    _ = _ := by dsimp only [M]; ring

end NearCell

export NearCell (score_variance)

end

end BFAbsolute.Tail
