import BFAbsolute.Head.FullCut

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
open scoped BigOperators

/-- Indicator of an event of the original labelled permutation. -/
noncomputable def eventScore {I : Instance} (E : Order I → Prop) (π : Order I) : ℝ := by
  classical
  exact if E π then 1 else 0

theorem eventScore_nonneg {I : Instance} (E : Order I → Prop) (π : Order I) : 0 ≤ eventScore E π := by
  classical
  unfold eventScore
  split <;> norm_num

private theorem pay_top (I : Instance) (π : Order I) (C : ℕ)
    (hcap : bins I π ≤ C) (S : ℝ) (hS : 0 ≤ S) (hpay : bins I π = C → 1 ≤ S) :
    (bins I π : ℝ) ≤ (C : ℝ) - 1 + S := by
  by_cases ht : bins I π = C
  · rw [ht]
    linarith only [hpay ht]
  · have hlt : bins I π + 1 ≤ C := by omega
    have hreal : (bins I π : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast hlt
    linarith only [hreal, hS]

/-- Six full-price top bills, with the partial payment for E2 counted only
once. All evidence concerns one original shuffle law; no independence. -/
theorem full_six_of_events (I : Instance) (hk : opt I = 6) (hcap : ∀ π, bins I π ≤ 10)
    (E1 E2 : Order I → Prop)
    (hpoint : ∀ π, bins I π = 10 →
      1 / 3 ≤ maxPrefix I π (1 / 3) (4 / 3) ∨ E1 π ∨
        (5 / 18 ≤ maxPrefix I π (1 / 3) (4 / 3) ∧ E2 π))
    (hm : permMean I (fun π => maxPrefix I π (1 / 3) (4 / 3)) ≤ 786629 / (204204 * 18 : ℝ))
    (he1 : permMean I (eventScore E1) ≤ 11923 / (380160 : ℝ))
    (he2 : permMean I (eventScore E2) ≤ 8491 / (59400 : ℝ)) : ratio I ≤ (34 / 21 : ℝ) := by
  classical
  let M (π : Order I) := maxPrefix I π (1 / 3) (4 / 3)
  let S (π : Order I) := 3 * M π + eventScore E1 π + (1 / 6) * eventScore E2 π
  have hb (π : Order I) : (bins I π : ℝ) ≤ 9 + S π := by
    have hn := maxPrefix_nonneg I π (1 / 3) (4 / 3)
    have h1 := eventScore_nonneg E1 π
    have h2 := eventScore_nonneg E2 π
    have hN : 0 ≤ S π := by dsimp only [S, M]; linarith only [hn, h1, h2]
    have ht : bins I π = 10 → 1 ≤ S π := by
      intro h
      rcases hpoint π h with h | h | ⟨h, h'⟩
      · dsimp only [S, M]; linarith only [h, h1, h2]
      · have he : eventScore E1 π = 1 := by unfold eventScore; exact if_pos h
        dsimp only [S, M]; rw [he]; linarith only [hn, h2]
      · have he : eventScore E2 π = 1 := by unfold eventScore; exact if_pos h'
        dsimp only [S, M]; rw [he]; linarith only [h, h1]
    have h := pay_top I π 10 (hcap π) (S π) hN ht
    norm_num at h
    exact h
  change expectedBins I / (opt I : ℝ) ≤ _
  rw [hk]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < (↑(6 : ℕ) : ℝ))).2
  change permMean I (fun π => (bins I π : ℝ)) ≤ _
  simp only [permMean_eq_expect] at hm he1 he2 ⊢
  have hmean := Finset.expect_le_expect (s := (Finset.univ : Finset (Order I))) (fun π _ => hb π)
  dsimp only [S] at hmean
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at hmean
  change (𝔼 π, M π) ≤ _ at hm
  linarith only [hmean, hm, he1, he2]

/-- Eight full-price top bills. The short residue is bounded by its
unconditional labelled event probability. -/
theorem full_eight_of_event (I : Instance) (hk : opt I = 8) (hcap : ∀ π, bins I π ≤ 13)
    (E8 : Order I → Prop)
    (hpoint : ∀ π, bins I π = 13 → 9 / 26 ≤ maxPrefix I π (1 / 3) (18 / 13) ∨ E8 π)
    (hm : permMean I (fun π => maxPrefix I π (1 / 3) (18 / 13)) ≤ 354313811 / (47805615 * 26 : ℝ))
    (he : permMean I (eventScore E8) ≤ 7472053 / (129729600 : ℝ)) : ratio I ≤ (34 / 21 : ℝ) := by
  classical
  let M (π : Order I) := maxPrefix I π (1 / 3) (18 / 13)
  let S (π : Order I) := (26 / 9) * M π + eventScore E8 π
  have hb (π : Order I) : (bins I π : ℝ) ≤ 12 + S π := by
    have hn := maxPrefix_nonneg I π (1 / 3) (18 / 13)
    have hE := eventScore_nonneg E8 π
    have hN : 0 ≤ S π := by dsimp only [S, M]; linarith only [hn, hE]
    have ht : bins I π = 13 → 1 ≤ S π := by
      intro h
      rcases hpoint π h with h | h
      · dsimp only [S, M]; linarith only [h, hE]
      · have he : eventScore E8 π = 1 := by unfold eventScore; exact if_pos h
        dsimp only [S, M]; rw [he]; linarith only [hn]
    have h := pay_top I π 13 (hcap π) (S π) hN ht
    norm_num at h
    exact h
  change expectedBins I / (opt I : ℝ) ≤ _
  rw [hk]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < (↑(8 : ℕ) : ℝ))).2
  change permMean I (fun π => (bins I π : ℝ)) ≤ _
  simp only [permMean_eq_expect] at hm he ⊢
  have hmean := Finset.expect_le_expect (s := (Finset.univ : Finset (Order I))) (fun π _ => hb π)
  dsimp only [S] at hmean
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at hmean
  change (𝔼 π, M π) ≤ _ at hm
  linarith only [hmean, hm, he]

end BFAbsolute.Head
