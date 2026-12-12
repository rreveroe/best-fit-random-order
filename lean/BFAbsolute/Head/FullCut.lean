import BFAbsolute.Head.FullRows
import BFAbsolute.Head.TopCut

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

noncomputable section

/-- Under full third price, every dust label belongs to the residual part of
its optimal large-medium row and therefore has size strictly below one sixth. -/
theorem full_third_dust_lt_sixth (I : Instance)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ)) (a : Label I)
    (ha : I.size a ≤ 1 / 3) : I.size a < 1 / 6 := by
  classical
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  let S := Finset.univ.filter fun i : Label I => f i = f a
  have hv : (∑ i ∈ S, I.size i) ≤ 1 := hf (f a)
  have hp : (∑ i ∈ S, priceUnits (1 / 3) (I.size i)) = 3 :=
    full_third_opt_units I f hf hfull (f a)
  obtain ⟨l, _, m, _, _, hl, _, hm, _, hres⟩ :=
    full_third_row S I.size (fun i _ => I.size_pos i) hv hp
  have hal : a ≠ l := by intro he; rw [← he] at hl; linarith only [ha, hl]
  have ham : a ≠ m := by intro he; rw [← he] at hm; linarith only [ha, hm]
  have hmem : a ∈ (S.erase l).erase m := Finset.mem_erase.mpr
    ⟨ham, Finset.mem_erase.mpr ⟨hal, by simp [S]⟩⟩
  exact (Finset.single_le_sum (fun i _ => (I.size_pos i).le) hmem).trans_lt hres

/-- Changing the cut threshold from a third to a sixth does not move the
arrival clock on a full-price input. Pricing still uses one third. -/
theorem full_third_cutTime_eq_sixth (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ)) :
    cutTime I π (1 / 6) = cutTime I π (1 / 3) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨j, hj, hd, hl⟩ := cutTime_nonempty I π (1 / 6) (by omega)
    have hsmall : I.size (π j) ≤ 1 / 3 := by linarith only [hd]
    exact (not_lt_of_ge hl) (after_cut_no_low_dust I π (1 / 3) j (by omega) hsmall)
  · by_contra! h
    obtain ⟨j, hj, hd, hl⟩ := cutTime_nonempty I π (1 / 3) (by omega)
    have hsmall := (full_third_dust_lt_sixth I hfull (π j) hd).le
    exact (not_lt_of_ge hl) (after_cut_no_low_dust I π (1 / 6) j (by omega) hsmall)

private theorem cutTime_ne_zero_of_two_old (I : Instance) (π : Order I) (q : ℝ)
    (hmany : 2 ≤ oldCount I π q) : cutTime I π q ≠ 0 := by
  intro h
  have hcount : oldCount I π q = 0 := by simp [h, stateAfter, runFrom]
  omega

/-- If at least two old bins exist, a pair has total load above one and every
other old bin contributes at least five sixths. -/
theorem full_third_cut_pair_volume (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (hmany : 2 ≤ oldCount I π (1 / 3)) :
    1 + ((oldCount I π (1 / 3) : ℝ) - 2) * (5 / 6) <
      (stateAfter I π (cutTime I π (1 / 3))).sum := by
  have hcut := full_third_cutTime_eq_sixth I π hfull
  have hn : 2 ≤ oldCount I π (1 / 6) := by
    change 2 ≤ (stateAfter I π (cutTime I π (1 / 6))).length
    rw [hcut]
    exact hmany
  obtain ⟨j, hj, hs, hl⟩ := cutTime_nonempty I π (1 / 6) (cutTime_ne_zero_of_two_old I π _ hn)
  have h := cut_volume_pair I π (1 / 6) j hj hs hl hn
  dsimp only at h
  rw [hcut] at h
  linarith only [h]

/-- When old return payments do not cover the debit, the actual cut target
already exceeds one half; all other old bins contribute at least five sixths. -/
theorem full_third_cut_target_volume (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (hmany : 2 ≤ oldCount I π (1 / 3))
    (hunpaid : oldReturnPrice I π (1 / 3) < debit I π (1 / 3)) :
    1 / 2 + ((oldCount I π (1 / 3) : ℝ) - 1) * (5 / 6) <
      (stateAfter I π (cutTime I π (1 / 3))).sum := by
  have hcut := full_third_cutTime_eq_sixth I π hfull
  have hn : 2 ≤ oldCount I π (1 / 6) := by
    change 2 ≤ (stateAfter I π (cutTime I π (1 / 6))).length
    rw [hcut]
    exact hmany
  obtain ⟨j, hj, hs, hl⟩ := cutTime_nonempty I π (1 / 6) (cutTime_ne_zero_of_two_old I π _ hn)
  let s := stateAfter I π (cutTime I π (1 / 6))
  let b : Fin s.length := ⟨destAt I π j, by dsimp only [s]; rw [← hj]; exact destAt_lt I π j⟩
  have hc : ((s.length : ℝ) - 1) * (1 - 1 / 6) ≤ s.sum - s.get b :=
    old_count_correction I π (1 / 6) j hj hs hl
  have hload : ∀ a : Fin s.length, (1 / 2 : ℝ) < s.get a := by
    dsimp only [s]
    rw [hcut]
    exact old_load_gt_half_of_debit_gt I π (1 / 3) hunpaid
  have hv : 1 / 2 + ((s.length : ℝ) - 1) * (5 / 6) < s.sum := by linarith only [hc, hload b]
  dsimp only [s] at hv
  rw [hcut] at hv
  exact hv

private theorem cut_volume_le_peak_add_price (I : Instance) (π : Order I) (r : ℝ) :
    r * (stateAfter I π (cutTime I π (1 / 3))).sum - prefixPrice I π (1 / 3) ≤
      maxPrefix I π (1 / 3) r := by
  rw [← cut_prefix_eq_volume]
  exact prefixIncrement_le_max I π (1 / 3) r (cutTime_le I π (1 / 3))

private theorem debit_le_half (I : Instance) (π : Order I) (q : ℝ) : debit I π q ≤ 1 / 2 := by
  rcases debit_eq_zero_or_half I π q with h | h
  · rw [h]; norm_num
  · rw [h]

/-- With coefficient 18/13, a full-price long cut at one box above price
forces the strict 9/26 peak bound. -/
theorem full_third_long_peak_eighteen_thirteenths (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (htop : totalPrice I (1 / 3) + 1 ≤ (bins I π : ℝ))
    (hmany : 2 ≤ oldCount I π (1 / 3)) :
    (9 / 26 : ℝ) < maxPrefix I π (1 / 3) (18 / 13) := by
  have hb := balance I π (1 / 3)
  have hpeak := cut_volume_le_peak_add_price I π (18 / 13)
  have hcount : (2 : ℝ) ≤ oldCount I π (1 / 3) := by exact_mod_cast hmany
  by_cases hpaid : debit I π (1 / 3) ≤ oldReturnPrice I π (1 / 3)
  · linarith only [hb, hpeak, hcount, htop, hpaid, full_third_cut_pair_volume I π hfull hmany]
  · have hu := full_third_cut_target_volume I π hfull hmany (lt_of_not_ge hpaid)
    linarith only [hb, hpeak, hcount, htop, hu, debit_le_half I π (1 / 3),
      oldReturnPrice_nonneg I π (1 / 3)]

/-- Eight optimal bins, thirteen actual bins, and at least two old bins force
the peak bound at the unadjusted eight-bin scaling. -/
theorem full_third_eight_long_peak (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 12) (hopt : opt I = 8) (hB : bins I π = 13)
    (hmany : 2 ≤ oldCount I π (1 / 3)) :
    (9 / 26 : ℝ) < maxPrefix I π (1 / 3) (18 / 13) := by
  apply full_third_long_peak_eighteen_thirteenths I π _ _ hmany
  · rw [hfull, hopt]; norm_num
  · rw [hfull, hB]; norm_num

/-- At coefficient 4/3 the pair-volume branch pays the high threshold and
adds one ninth per old bin beyond two. -/
theorem full_third_long_peak_paid (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (htop : totalPrice I (1 / 3) + 1 ≤ (bins I π : ℝ)) (hmany : 2 ≤ oldCount I π (1 / 3))
    (hpaid : debit I π (1 / 3) ≤ oldReturnPrice I π (1 / 3)) :
    1 / 3 + ((oldCount I π (1 / 3) : ℝ) - 2) / 9 < maxPrefix I π (1 / 3) (4 / 3) := by
  linarith only [balance I π (1 / 3), cut_volume_le_peak_add_price I π (4 / 3),
    htop, hpaid, full_third_cut_pair_volume I π hfull hmany]

/-- At coefficient 4/3 the target-load branch pays the low threshold and adds
one ninth per old bin beyond two. -/
theorem full_third_long_peak_unpaid (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (htop : totalPrice I (1 / 3) + 1 ≤ (bins I π : ℝ)) (hmany : 2 ≤ oldCount I π (1 / 3))
    (hunpaid : oldReturnPrice I π (1 / 3) < debit I π (1 / 3)) :
    5 / 18 + ((oldCount I π (1 / 3) : ℝ) - 2) / 9 < maxPrefix I π (1 / 3) (4 / 3) := by
  linarith only [balance I π (1 / 3), cut_volume_le_peak_add_price I π (4 / 3),
    htop, full_third_cut_target_volume I π hfull hmany hunpaid, debit_le_half I π (1 / 3),
    oldReturnPrice_nonneg I π (1 / 3)]

/-- The actual third-price prefix is on the half-integer grid. -/
theorem third_prefixPrice_eq_half_units (I : Instance) (π : Order I) :
    prefixPrice I π (1 / 3) =
      (↑(∑ j ∈ positions I (cutTime I π (1 / 3)), priceUnits (1 / 3) (I.size (π j))) : ℝ) / 2 := by
  simp only [prefixPrice, price, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

/-- Low-peak residue of the full six-bin long cut: exactly two old bins, a
one-and-a-half prefix, no old returns paid, and one half-price debit. Even
in this residue the actual peak is strictly above 5/18. -/
theorem full_third_six_long_low_peak (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hopt : opt I = 6) (hB : bins I π = 10)
    (hmany : 2 ≤ oldCount I π (1 / 3)) (hpeaklo : maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3) :
    oldCount I π (1 / 3) = 2 ∧ prefixPrice I π (1 / 3) = 3 / 2 ∧
      oldReturnPrice I π (1 / 3) = 0 ∧ debit I π (1 / 3) = 1 / 2 ∧
      (5 / 18 : ℝ) < maxPrefix I π (1 / 3) (4 / 3) := by
  have hf : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ) := by rw [hfull, hopt]; norm_num
  have htop : totalPrice I (1 / 3) + 1 ≤ (bins I π : ℝ) := by rw [hfull, hB]; norm_num
  have hb := balance I π (1 / 3)
  rw [hfull, hB] at hb
  have hpeak := cut_volume_le_peak_add_price I π (4 / 3)
  have hcount : (2 : ℝ) ≤ oldCount I π (1 / 3) := by exact_mod_cast hmany
  have hunpaid : oldReturnPrice I π (1 / 3) < debit I π (1 / 3) := by
    apply lt_of_not_ge
    intro hpaid
    linarith only [hcount, hpeaklo, full_third_long_peak_paid I π hf htop hmany hpaid]
  have hvol := full_third_cut_target_volume I π hf hmany hunpaid
  have hreturn := oldReturnPrice_nonneg I π (1 / 3)
  have hdebit := debit_le_half I π (1 / 3)
  have hbranch := full_third_long_peak_unpaid I π hf htop hmany hunpaid
  have hL : (5 / 18 : ℝ) < maxPrefix I π (1 / 3) (4 / 3) := by
    linarith only [hbranch, hcount]
  have htwo : oldCount I π (1 / 3) = 2 := by
    by_contra hne
    have hthree : (3 : ℝ) ≤ oldCount I π (1 / 3) := by
      exact_mod_cast (show 3 ≤ oldCount I π (1 / 3) by omega)
    linarith only [hbranch, hthree, hpeaklo]
  have hfprice : prefixPrice I π (1 / 3) = 3 / 2 := by
    let u := ∑ j ∈ positions I (cutTime I π (1 / 3)), priceUnits (1 / 3) (I.size (π j))
    have hgrid : prefixPrice I π (1 / 3) = (u : ℝ) / 2 := third_prefixPrice_eq_half_units I π
    rw [htwo] at hb hvol
    have hup : u ≤ 3 := by
      exact_mod_cast (show (u : ℝ) ≤ 3 by linarith only [hb, hreturn, hdebit, hgrid])
    have hlo : 3 ≤ u := by
      by_contra hnot
      have hle : (u : ℝ) ≤ 2 := by exact_mod_cast (show u ≤ 2 by omega)
      linarith only [hle, hgrid, hvol, hpeak, hpeaklo]
    rw [hgrid, Nat.le_antisymm hup hlo]
    norm_num
  have hreturnZero := oldReturnPrice_eq_zero_of_lt_half I π (1 / 3) (hunpaid.trans_le hdebit)
  have hdebitHalf : debit I π (1 / 3) = 1 / 2 := by
    rcases debit_eq_zero_or_half I π (1 / 3) with hz | hh
    · linarith only [hunpaid, hreturnZero, hz]
    · exact hh
  exact ⟨htwo, hfprice, hreturnZero, hdebitHalf, hL⟩

/-- Pointwise six-bin long-cut dichotomy, before any projected-word counting. -/
theorem full_third_six_long_peak_or_residue (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hopt : opt I = 6) (hB : bins I π = 10)
    (hmany : 2 ≤ oldCount I π (1 / 3)) :
    (1 / 3 : ℝ) < maxPrefix I π (1 / 3) (4 / 3) ∨
      (oldCount I π (1 / 3) = 2 ∧ prefixPrice I π (1 / 3) = 3 / 2 ∧
        oldReturnPrice I π (1 / 3) = 0 ∧ debit I π (1 / 3) = 1 / 2 ∧
        (5 / 18 : ℝ) < maxPrefix I π (1 / 3) (4 / 3)) := by
  by_cases hpeak : (1 / 3 : ℝ) < maxPrefix I π (1 / 3) (4 / 3)
  · exact Or.inl hpeak
  · exact Or.inr (full_third_six_long_low_peak I π hfull hopt hB hmany (le_of_not_gt hpeak))

end

end BFAbsolute.Head
