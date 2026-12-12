import BFAbsolute.Head.TopCut

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

/-- With third pricing, a run above the short-cut baseline pays a strictly
smaller cut correction than one bin. -/
theorem third_top_cut (I : Instance) (π : Order I)
    (htop : 1 + totalPrice I (1 / 3) < (bins I π : ℝ)) :
    (bins I π : ℝ) < totalPrice I (1 / 3) + maxPrefix I π (1 / 3) (3 / 2) + 3 / 4 := by
  let q : ℝ := 1 / 3
  let t := cutTime I π q
  let s := stateAfter I π t
  have hb : (bins I π : ℝ) ≤ (s.length : ℝ) + totalPrice I q - prefixPrice I π q -
      oldReturnPrice I π q + debit I π q := balance I π q
  have hp₀ : 0 ≤ prefixPrice I π q := Finset.sum_nonneg (fun _ _ => price_nonneg ..)
  by_cases hz : t = 0
  · linarith only [htop, empty_cut_bound I π q hz]
  obtain ⟨j, hj, hs, hl⟩ := cutTime_nonempty I π q hz
  let b : Fin s.length := ⟨destAt I π j, by dsimp only [s, t]; rw [← hj]; exact destAt_lt I π j⟩
  have hpeak := prefixIncrement_le_max I π q (3 / 2) (cutTime_le I π q)
  rw [cut_prefix_eq_volume] at hpeak
  change (3 / 2 : ℝ) * s.sum - prefixPrice I π q ≤ _ at hpeak
  change (bins I π : ℝ) < totalPrice I q + maxPrefix I π q (3 / 2) + 3 / 4
  by_cases hpaid : debit I π q ≤ oldReturnPrice I π q
  · by_cases hmany : 2 ≤ s.length
    · have hvol := cut_volume_pair I π q j hj hs hl hmany
      change 1 + ((s.length : ℝ) - 2) * (1 - q) < s.sum at hvol
      dsimp only [q] at hvol
      linarith only [hvol, hpeak, hpaid, hb]
    · have hlen : s.length ≤ 1 := by omega
      have hlen' : (s.length : ℝ) ≤ 1 := by exact_mod_cast hlen
      linarith only [htop, hb, hlen', hpaid, hp₀]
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

/-- Budgeted pre-shuffle reduction of the third-price signed increments.
The peak bound is pointwise and holds for any chosen nonnegative debit. -/
theorem third_peak_le_reduced_add (I : Instance) (π : Order I) (d : Label I → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    maxPrefix I π (1 / 3) (3 / 2) ≤
      peak (wordStep (fun j => (3 / 2 : ℝ) * I.size (π j) - price (1 / 3) (I.size (π j)) - d (π j))) I.n + ∑ i, d i := by
  rw [← peak_eq_cut_maxPrefix]
  apply Finset.sup'_le _ _ _
  intro t ht
  have ht' : t ≤ I.n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hp := height_le_peak (wordStep (fun j =>
    (3 / 2 : ℝ) * I.size (π j) - price (1 / 3) (I.size (π j)) - d (π j))) ht'
  rw [height_wordStep_eq_sum_cast _ ht', Finset.sum_sub_distrib] at hp
  rw [height_wordStep_eq_sum_cast _ ht']
  let f (j : Fin t) : Fin I.n := j.castLE ht'
  have hs : (∑ j : Fin t, d (π (j.castLE ht'))) ≤ ∑ j : Fin I.n, d (π j) := by
    change (∑ j : Fin t, d (π (f j))) ≤ _
    have he : (∑ j ∈ Finset.univ.image f, d (π j)) = ∑ j : Fin t, d (π (f j)) :=
      Finset.sum_image (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin I.n => z.val) h))
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hd (π j))
  rw [Equiv.sum_comp π d] at hs
  linarith only [hp, hs]

/-- A third-price top run above the short-cut baseline forces the reduced
linear peak to be strictly larger than `1/4`. The pivot lemma will bound the
probability of this necessary condition, not of the converse. -/
theorem third_top_requires_peak (I : Instance) (π : Order I) (d : Label I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hP : totalPrice I (1 / 3) < (3 / 2 : ℝ) * (opt I : ℝ))
    (hpay : totalPrice I (1 / 3) + ∑ i, d i ≤ (3 / 2 : ℝ) * (opt I : ℝ))
    (hB : (3 / 2 : ℝ) * (opt I : ℝ) + 1 ≤ (bins I π : ℝ)) :
    (1 / 4 : ℝ) < peak (wordStep (fun j =>
      (3 / 2 : ℝ) * I.size (π j) - price (1 / 3) (I.size (π j)) - d (π j))) I.n := by
  have hcut := third_top_cut I π (by linarith only [hB, hP])
  have hpeak := third_peak_le_reduced_add I π d hd
  linarith only [hcut, hpeak, hpay, hB]

end BFAbsolute.Head
