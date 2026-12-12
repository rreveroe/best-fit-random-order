import BFAbsolute.Prefix.AugmentedPeak

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

private theorem volume_at (I : Instance) (π : Order I) (t : ℕ) (ht : t ≤ I.n) :
    (stateAfter I π t).sum = ∑ j ∈ positions I t, I.size (π j) := by
  induction t with
  | zero => simp [positions, stateAfter, runFrom]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change (stateAfter I π (j.val + 1)).sum = ∑ i ∈ positions I (j.val + 1), I.size (π i)
    rw [stateAfter_succ, sum_step, ih (by omega), positions_succ, Finset.sum_insert (by simp), add_comm]

private theorem sum_get (s : State) : (∑ i : Fin s.length, s.get i) = s.sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n hn hm
    simp

/-- One pair at a nonempty cut has joint load strictly above one, and every
other old bin separately has load above one minus the dust threshold. -/
theorem cut_volume_pair (I : Instance) (π : Order I) (q : ℝ) (j : Fin I.n)
    (hj : j.val + 1 = cutTime I π q) (hsmall : I.size (π j) ≤ q)
    (hlow : preLoad I π j ≤ 1 / 2) (hcount : 2 ≤ oldCount I π q) :
    let s := stateAfter I π (cutTime I π q)
    1 + ((s.length : ℝ) - 2) * (1 - q) < s.sum := by
  dsimp only
  classical
  let t := cutTime I π q
  let s := stateAfter I π t
  change 1 + ((s.length : ℝ) - 2) * (1 - q) < s.sum
  have hc : 2 ≤ s.length := hcount
  let b : Fin s.length := ⟨destAt I π j, by dsimp only [s, t]; rw [← hj]; exact destAt_lt I π j⟩
  let a : Fin s.length := ⟨if b.val = 0 then 1 else 0, by split <;> omega⟩
  have hab : a ≠ b := by
    intro h
    have hv : a.val = b.val := congrArg Fin.val h
    dsimp only [a] at hv
    split at hv <;> omega
  let S := ((Finset.univ : Finset (Fin s.length)).erase b).erase a
  have hrests (i : Fin s.length) (hi : i ∈ S) : 1 - q ≤ s.get i := by
    have hne : i.val ≠ destAt I π j := by
      intro he; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1 (Fin.ext he)
    exact (cut_other_load I π q j hj hsmall hlow i hne).le
  have hs := Finset.sum_le_sum hrests
  have hmem : a ∈ (Finset.univ : Finset (Fin s.length)).erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  have hsc : (S.card : ℝ) = (s.length : ℝ) - 2 := by
    rw [show S = _ by rfl, Finset.card_erase_of_mem hmem,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have h₁ : 1 ≤ s.length - 1 := by omega
    have h₂ : 1 ≤ s.length := by omega
    rw [Nat.cast_sub h₁, Nat.cast_sub h₂]
    norm_num
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hsc] at hs
  have hsum : (∑ i ∈ S, s.get i) + s.get a + s.get b = s.sum := by
    rw [Finset.sum_erase_add _ _ hmem, Finset.sum_erase_add _ _ (Finset.mem_univ b), sum_get]
  have hp := pair_load_gt_one I π t (cutTime_le I π q) a b hab
  change 1 < s.get a + s.get b at hp
  linarith only [hs, hsum, hp]

theorem quarter_cut_volume_pair (I : Instance) (π : Order I) (j : Fin I.n)
    (hj : j.val + 1 = cutTime I π (1 / 4)) (hsmall : I.size (π j) ≤ 1 / 4)
    (hlow : preLoad I π j ≤ 1 / 2) (hcount : 2 ≤ oldCount I π (1 / 4)) :
    let s := stateAfter I π (cutTime I π (1 / 4))
    (4 / 3 : ℝ) * s.sum + 2 / 3 > (s.length : ℝ) := by
  dsimp only
  have h := cut_volume_pair I π (1 / 4) j hj hsmall hlow hcount
  dsimp only at h
  linarith only [h]

theorem cut_prefix_eq_volume (I : Instance) (π : Order I) (q r : ℝ) :
    prefixIncrement I π q r (cutTime I π q) =
      r * (stateAfter I π (cutTime I π q)).sum - prefixPrice I π q := by
  rw [volume_at I π (cutTime I π q) (cutTime_le I π q), Finset.mul_sum]
  simp only [prefixIncrement, prefixPrice, Finset.sum_sub_distrib]

/-- Above the paid one-old-bin baseline, the actual quarter-price ledger
needs at most five sixths beyond its price and unadjusted prefix peak. -/
theorem quarter_top_cut (I : Instance) (π : Order I)
    (htop : 1 + totalPrice I (1 / 4) < (bins I π : ℝ)) :
    (bins I π : ℝ) ≤ totalPrice I (1 / 4) + maxPrefix I π (1 / 4) (4 / 3) + 5 / 6 := by
  let q : ℝ := 1 / 4
  let t := cutTime I π q
  let s := stateAfter I π t
  have hb : (bins I π : ℝ) ≤ (s.length : ℝ) + totalPrice I q - prefixPrice I π q -
      oldReturnPrice I π q + debit I π q := balance I π q
  have hprefix : 0 ≤ prefixPrice I π q := Finset.sum_nonneg (fun _ _ => price_nonneg ..)
  by_cases hz : t = 0
  · linarith only [htop, empty_cut_bound I π q hz]
  obtain ⟨j, hj, hs, hl⟩ := cutTime_nonempty I π q hz
  let b : Fin s.length := ⟨destAt I π j, by dsimp only [s, t]; rw [← hj]; exact destAt_lt I π j⟩
  have hpeak := prefixIncrement_le_max I π q (4 / 3) (cutTime_le I π q)
  have hf : prefixIncrement I π q (4 / 3) t = (4 / 3 : ℝ) * s.sum - prefixPrice I π q :=
    cut_prefix_eq_volume I π q (4 / 3)
  change prefixIncrement I π q (4 / 3) t ≤ _ at hpeak
  rw [hf] at hpeak
  change (bins I π : ℝ) ≤ totalPrice I q + maxPrefix I π q (4 / 3) + 5 / 6
  by_cases hpaid : debit I π q ≤ oldReturnPrice I π q
  · by_cases hmany : 2 ≤ s.length
    · have hvol := quarter_cut_volume_pair I π j hj hs hl hmany
      change (s.length : ℝ) < (4 / 3 : ℝ) * s.sum + 2 / 3 at hvol
      linarith only [hvol, hpeak, hpaid, hb]
    · have hlen : s.length ≤ 1 := by omega
      have hlen' : (s.length : ℝ) ≤ 1 := by exact_mod_cast hlen
      linarith only [htop, hb, hlen', hpaid, hprefix]
  · have hcount := old_count_correction I π q j hj hs hl
    change ((s.length : ℝ) - 1) * (1 - q) ≤ s.sum - s.get b at hcount
    dsimp only [q] at hcount
    have hload := old_load_gt_half_of_debit_gt I π q (lt_of_not_ge hpaid) b
    change (1 / 2 : ℝ) < s.get b at hload
    have hd : debit I π q ≤ 1 / 2 := by
      rcases debit_eq_zero_or_half I π q with h | h
      · rw [h]; norm_num
      · exact h.le
    linarith only [hcount, hload, hd, oldReturnPrice_nonneg I π q, hpeak, hb]

/-- The high-bin event forces the unpaid quarter-price peak to cover the
integer threshold. This does not compare probabilities by majorization. -/
theorem quarter_top_clipped (I : Instance) (π : Order I) (C : ℕ)
    (hC : 1 + (3 / 2 : ℝ) * (opt I : ℝ) < (C : ℝ)) (hB : C ≤ bins I π) :
    (C : ℝ) - (3 / 2 : ℝ) * (opt I : ℝ) - 5 / 6 ≤ clipped I 0 π := by
  have hB' : (C : ℝ) ≤ (bins I π : ℝ) := by exact_mod_cast hB
  have hP := totalPrice_le I (1 / 4) le_rfl
  have htop := quarter_top_cut I π (by linarith only [hC, hB', hP])
  have hclip := le_max_left (maxPrefix I π (1 / 4) (4 / 3) -
    (deficit I - (0 : ℝ) * (opt I : ℝ))) 0
  change _ ≤ clipped I 0 π at hclip
  unfold deficit at hclip
  linarith only [hB', htop, hclip]

/-- A top-bin indicator is paid by a positive part, not by a comparison of
peak tails. `C` is any independently supplied integer pointwise bound. -/
theorem quarter_top_positive_part (I : Instance) (π : Order I) (C : ℕ)
    (hC : 1 + (3 / 2 : ℝ) * (opt I : ℝ) < (C : ℝ)) (hB : bins I π ≤ C)
    (u : ℝ) (hu : u < 6 * (C : ℝ) - 9 * (opt I : ℝ) - 5) :
    (bins I π : ℝ) ≤ (C : ℝ) - 1 +
      max (6 * clipped I 0 π - u) 0 / (6 * (C : ℝ) - 9 * (opt I : ℝ) - 5 - u) := by
  have hden := sub_pos.mpr hu
  by_cases htop : C ≤ bins I π
  · have hcl := quarter_top_clipped I π C hC htop
    have hpay := le_max_left (6 * clipped I 0 π - u) 0
    have hunit : 1 ≤ max (6 * clipped I 0 π - u) 0 /
        (6 * (C : ℝ) - 9 * (opt I : ℝ) - 5 - u) := by
      apply (le_div_iff₀ hden).2
      linarith only [hcl, hpay]
    rw [Nat.le_antisymm hB htop]
    linarith only [hunit]
  · have hsmall : bins I π + 1 ≤ C := by omega
    have hsmall' : (bins I π : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast hsmall
    have hpay := div_nonneg (le_max_right (6 * clipped I 0 π - u) 0) hden.le
    linarith only [hsmall', hpay]

/-- Project the augmented permutations back to the original run, then average
only a monotone positive part of the peak. The augmented coordinates never run BF. -/
theorem expected_quarter_top_le_of_augmented (I : Instance) (C : ℕ)
    (hC : 1 + (3 / 2 : ℝ) * (opt I : ℝ) < (C : ℝ)) (hB : ∀ π, bins I π ≤ C)
    (u : ℝ) (hu : u < 6 * (C : ℝ) - 9 * (opt I : ℝ) - 5)
    (v : ℕ) (d : Fin (I.n + v) → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ deficit I) :
    expectedBins I ≤ (C : ℝ) - 1 +
      (𝔼 σ : Equiv.Perm (Fin (I.n + v)),
        max (6 * peak (wordStep (fun j => liftIncrement (fun i =>
          (4 / 3 : ℝ) * I.size i - price (1 / 4) (I.size i)) d (σ j))) (I.n + v) - u) 0) /
        (6 * (C : ℝ) - 9 * (opt I : ℝ) - 5 - u) := by
  classical
  let den := 6 * (C : ℝ) - 9 * (opt I : ℝ) - 5 - u
  have hden : 0 < den := sub_pos.mpr hu
  let X (σ : Equiv.Perm (Fin (I.n + v))) : ℝ :=
    peak (wordStep (fun j => liftIncrement (fun i =>
      (4 / 3 : ℝ) * I.size i - price (1 / 4) (I.size i)) d (σ j))) (I.n + v)
  change expectedBins I ≤ (C : ℝ) - 1 + (𝔼 σ, max (6 * X σ - u) 0) / den
  change permMean I (fun π => (bins I π : ℝ)) ≤ _
  rw [permMean_eq_expect, ← realOrder_uniform I.n v (fun π => (bins I π : ℝ))]
  calc
    _ ≤ 𝔼 σ, ((C : ℝ) - 1 + max (6 * X σ - u) 0 / den) := by
      apply Finset.expect_le_expect
      intro σ _
      have h := quarter_top_positive_part I (realOrder σ) C hC (hB _) u hu
      have hp : clipped I 0 (realOrder σ) ≤ X σ :=
        clipped_le_augmented_peak I 0 v d hd (by simpa using hs) σ
      apply h.trans
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ hden.le
      have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 6)
      exact max_le_max_right 0 (sub_le_sub_right hmul u)
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const, ← Finset.expect_div]
      exact ⟨1, Finset.mem_univ _⟩

end

end BFAbsolute.Head
