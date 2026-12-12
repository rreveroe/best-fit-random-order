import BFAbsolute.Cut.Balance

namespace BFAbsolute.Cut

open BFShared

noncomputable section

theorem price_nonneg (q x : ℝ) : 0 ≤ price q x := by unfold price; positivity

theorem half_le_price_of_core (q x : ℝ) (hq : q < x) : 1 / 2 ≤ price q x := by
  unfold price priceUnits
  rw [if_neg (not_le.mpr hq)]
  split <;> norm_num

theorem oldReturnPrice_nonneg (I : Instance) (π : Order I) (q : ℝ) : 0 ≤ oldReturnPrice I π q :=
  Finset.sum_nonneg fun _ _ => price_nonneg _ _

theorem dust_of_oldReturnPrice_lt_half (I : Instance) (π : Order I) (q : ℝ)
    (hprice : oldReturnPrice I π q < 1 / 2) (j : Fin I.n)
    (hafter : cutTime I π q ≤ j.val) (hold : destAt I π j < oldCount I π q) : I.size (π j) ≤ q := by
  by_contra! h
  have hmem : j ∈ (Finset.univ.filter fun i : Fin I.n => cutTime I π q ≤ i.val ∧ destAt I π i < oldCount I π q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hafter, hold⟩
  have hu : price q (I.size (π j)) ≤ oldReturnPrice I π q :=
    Finset.single_le_sum (fun i _ => price_nonneg q (I.size (π i))) hmem
  exact (not_le_of_gt hprice) ((half_le_price_of_core _ _ h).trans hu)

theorem oldReturnPrice_eq_zero_of_lt_half (I : Instance) (π : Order I) (q : ℝ)
    (h : oldReturnPrice I π q < 1 / 2) : oldReturnPrice I π q = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨_, hafter, hold⟩ := Finset.mem_filter.mp hj
  have h := dust_of_oldReturnPrice_lt_half I π q h j hafter hold
  simp [price, priceUnits, h]

/-- A bin which was at most half full at the cut is unchanged until its first core receipt. -/
theorem load_fixed_below_half (I : Instance) (π : Order I) (q : ℝ) (b : ℕ)
    (hlo : load (stateAfter I π (cutTime I π q)) b ≤ 1 / 2)
    (t : ℕ) (ht₀ : cutTime I π q ≤ t) (ht₁ : t ≤ I.n)
    (hunpaid : ∀ j : Fin I.n, cutTime I π q ≤ j.val → j.val < t → b = destAt I π j → I.size (π j) ≤ q) :
    load (stateAfter I π t) b = load (stateAfter I π (cutTime I π q)) b := by
  induction t with
  | zero => rw [Nat.eq_zero_of_le_zero ht₀]
  | succ t ih =>
    by_cases he : t + 1 = cutTime I π q
    · rw [he]
    have ht : cutTime I π q ≤ t := by omega
    let j : Fin I.n := ⟨t, by omega⟩
    have hp := ih ht (by omega) (fun i h₁ h₂ h₃ => hunpaid i h₁ (by omega) h₃)
    have hne : b ≠ destAt I π j := by
      intro hd
      have hcore := hunpaid j ht (Nat.lt_succ_self t) hd
      have hlow := after_cut_no_low_dust I π q j ht hcore
      change 1 / 2 < load (stateAfter I π t) (destAt I π j) at hlow
      rw [← hd, hp] at hlow
      exact (not_lt_of_ge hlo) hlow
    change load (stateAfter I π (j.val + 1)) b = _
    rw [load_succ, if_neg hne, add_zero]
    exact hp

theorem target_none_of_preLoad_zero (I : Instance) (π : Order I) (j : Fin I.n)
    (h : preLoad I π j = 0) : target (stateAfter I π j.val) (I.size (π j)) = none := by
  cases ht : target (stateAfter I π j.val) (I.size (π j)) with
  | none => rfl
  | some i =>
    have he : destAt I π j = i.val := by simp [destAt, ht]
    have hp := load_pos_of_lt I π j.val i.val i.isLt
    rw [preLoad, he] at h
    exact (ne_of_gt hp h).elim

/-- An uncovered new singleton proves that every old bin already exceeded half
at the cut, if the entire old return payment is below a half. -/
theorem old_load_gt_half_of_debit_gt (I : Instance) (π : Order I) (q : ℝ)
    (h : oldReturnPrice I π q < debit I π q) (b : Fin (oldCount I π q)) :
    1 / 2 < (stateAfter I π (cutTime I π q)).get b := by
  have hpay : oldReturnPrice I π q < 1 / 2 := by
    rcases debit_eq_zero_or_half I π q with hδ | hδ
    · exact ((not_lt_of_ge (oldReturnPrice_nonneg I π q)) (hδ ▸ h)).elim
    · exact hδ ▸ h
  have hex : (lowNew I π q).Nonempty := by
    by_contra hn
    rw [debit, Finset.not_nonempty_iff_eq_empty.mp hn] at h
    simp only [Finset.card_empty, Nat.cast_zero, zero_div] at h
    exact (not_lt_of_ge (oldReturnPrice_nonneg I π q)) h
  obtain ⟨B, hB⟩ := hex
  obtain ⟨hB₀, hB₁⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hB).1
  obtain ⟨j, _, hjhalf, hj, _⟩ := new_bare_medium_of_units_lt_two I π q B hB₀ hB₁ (Finset.mem_filter.mp hB).2
  have hjin : j ∈ receipts I π B I.n := by rw [hj]; simp
  have hd := (mem_receipts.mp hjin).2
  have hafter := cut_le_of_new_bin_receipt I π q B hB₀ j hd
  have hjzero : preLoad I π j = 0 := by
    rw [preLoad, ← hd, load_eq_sum_receipts I π B j.val j.isLt.le]
    have he : receipts I π B j.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hf : i ∈ receipts I π B I.n := mem_receipts.mpr ⟨i.isLt, (mem_receipts.mp hi).2⟩
      rw [hj, Finset.mem_singleton] at hf
      exact (lt_irrefl _) (hf ▸ (mem_receipts.mp hi).1)
    rw [he, Finset.sum_empty]
  apply lt_of_not_ge
  intro hlow
  have hconst := load_fixed_below_half I π q b.val
    (by rw [load_eq_get _ b]; exact hlow) j.val hafter j.isLt.le
    (fun i hi _ hd' => dust_of_oldReturnPrice_lt_half I π q hpay i hi (hd' ▸ b.isLt))
  have hpos : b.val < (stateAfter I π j.val).length :=
    b.isLt.trans_le (length_mono_between I π hafter j.isLt.le)
  let bi : Fin (stateAfter I π j.val).length := ⟨b.val, hpos⟩
  have hre := (target_eq_none_iff _ _).mp (target_none_of_preLoad_zero I π j hjzero) bi
  rw [load_eq_get _ bi, load_eq_get _ b] at hconst
  linarith

/-- All prefixes (including empty), using the actual arrival clock. -/
def prefixIncrement (I : Instance) (π : Order I) (q r : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ positions I t, (r * I.size (π j) - price q (I.size (π j)))

def maxPrefix (I : Instance) (π : Order I) (q r : ℝ) : ℝ :=
  (Finset.range (I.n + 1)).sup' (by simp) (prefixIncrement I π q r)

theorem prefixIncrement_le_max (I : Instance) (π : Order I) (q r : ℝ) {t : ℕ} (ht : t ≤ I.n) :
    prefixIncrement I π q r t ≤ maxPrefix I π q r := by
  apply Finset.le_sup'
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht)

theorem maxPrefix_nonneg (I : Instance) (π : Order I) (q r : ℝ) : 0 ≤ maxPrefix I π q r := by
  simpa [prefixIncrement, positions] using prefixIncrement_le_max I π q r (Nat.zero_le I.n)

private theorem prefix_volume (I : Instance) (π : Order I) (t : ℕ) (ht : t ≤ I.n) :
    (stateAfter I π t).sum = ∑ j ∈ positions I t, I.size (π j) := by
  induction t with
  | zero => simp [positions, stateAfter, runFrom]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change (stateAfter I π (j.val + 1)).sum = ∑ i ∈ positions I (j.val + 1), I.size (π i)
    rw [stateAfter_succ, sum_step, ih (by omega), positions_succ, Finset.sum_insert (by simp), add_comm]

theorem old_count_correction (I : Instance) (π : Order I) (q : ℝ)
    (j : Fin I.n) (hj : j.val + 1 = cutTime I π q) (hsize : I.size (π j) ≤ q) (hlow : preLoad I π j ≤ 1 / 2) :
    let s := stateAfter I π (cutTime I π q)
    let b : Fin s.length := ⟨destAt I π j, by
      change destAt I π j < (stateAfter I π (cutTime I π q)).length
      rw [← hj]
      exact destAt_lt I π j⟩
    ((s.length : ℝ) - 1) * (1 - q) ≤ s.sum - s.get b := by
  dsimp only
  classical
  let s := stateAfter I π (cutTime I π q)
  let b : Fin s.length := ⟨destAt I π j, by dsimp [s]; rw [← hj]; exact destAt_lt I π j⟩
  change ((s.length : ℝ) - 1) * (1 - q) ≤ s.sum - s.get b
  let S := (Finset.univ : Finset (Fin s.length)).erase b
  have h (i : Fin s.length) (hi : i ∈ S) : 1 - q ≤ s.get i := by
    have hib := (Finset.mem_erase.mp hi).1
    exact (cut_other_load I π q j hj hsize hlow i (fun he => hib (Fin.ext he))).le
  have hsum := Finset.sum_le_sum h
  have hcard : (S.card : ℝ) = (s.length : ℝ) - 1 := by
    have hp : 1 ≤ s.length := Nat.succ_le_of_lt (Nat.zero_lt_of_lt b.isLt)
    simp [S, Finset.card_erase_of_mem, Nat.cast_sub hp]
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have he : (∑ i ∈ S, s.get i) + s.get b = s.sum := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ b)]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro n hn hm
      simp
  linarith

theorem empty_cut_bound (I : Instance) (π : Order I) (q : ℝ) (hzero : cutTime I π q = 0) :
    (bins I π : ℝ) ≤ totalPrice I q + 1 / 2 := by
  have hb := balance I π q
  have hz : oldCount I π q = 0 := by simp [oldCount, hzero, stateAfter, runFrom]
  have hpf : prefixPrice I π q = 0 := by simp [prefixPrice, hzero, positions]
  have hreturn := oldReturnPrice_nonneg I π q
  rw [hz, Nat.cast_zero, hpf] at hb
  rcases debit_eq_zero_or_half I π q with hδ | hδ <;> rw [hδ] at hb <;> linarith

/-- ABS-RETURN: the ordinary cut bound, without paying any suffix witness. -/
theorem plain_return (I : Instance) (π : Order I) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (bins I π : ℝ) ≤ 1 + totalPrice I q + maxPrefix I π q (1 / (1 - q)) := by
  have hb := balance I π q
  have hp := prefixIncrement_le_max I π q (1 / (1 - q)) (cutTime_le I π q)
  by_cases hzero : cutTime I π q = 0
  · have h := empty_cut_bound I π q hzero
    have hm := maxPrefix_nonneg I π q (1 / (1 - q))
    linarith
  obtain ⟨j, hj, hsmall, hlow⟩ := cutTime_nonempty I π q hzero
  let s := stateAfter I π (cutTime I π q)
  let b : Fin s.length := ⟨destAt I π j, by dsimp [s]; rw [← hj]; exact destAt_lt I π j⟩
  have hcorr : ((s.length : ℝ) - 1) * (1 - q) ≤ s.sum - s.get b :=
    old_count_correction I π q j hj hsmall hlow
  have hr : 0 < 1 - q := sub_pos.mpr hq₁
  have hcount : (s.length : ℝ) ≤ 1 + (s.sum - s.get b) / (1 - q) := by
    linarith only [(le_div_iff₀ hr).mpr hcorr]
  have hbalance : debit I π q - oldReturnPrice I π q ≤ s.get b / (1 - q) := by
    by_cases hpaid : debit I π q ≤ oldReturnPrice I π q
    · have hpos : 0 ≤ s.get b := ((prefix_invariant I π _).1 _ (List.get_mem _ _)).1.le
      exact (sub_nonpos.mpr hpaid).trans (div_nonneg hpos hr.le)
    · have hold := old_load_gt_half_of_debit_gt I π q (lt_of_not_ge hpaid) b
      have hreturn := oldReturnPrice_nonneg I π q
      have hδ : debit I π q ≤ 1 / 2 := by
        rcases debit_eq_zero_or_half I π q with hδ | hδ
        · linarith
        · exact hδ.le
      have hhalf : 1 / 2 ≤ s.get b / (1 - q) := by
        apply (le_div_iff₀ hr).mpr
        linarith
      linarith
  have hfold : prefixIncrement I π q (1 / (1 - q)) (cutTime I π q) = s.sum / (1 - q) - prefixPrice I π q := by
    rw [prefixIncrement, Finset.sum_sub_distrib, ← Finset.mul_sum, ← prefix_volume I π _ (cutTime_le I π q)]
    change 1 / (1 - q) * s.sum - prefixPrice I π q = _
    ring
  rw [hfold] at hp
  change (bins I π : ℝ) ≤ (s.length : ℝ) + totalPrice I q - prefixPrice I π q - oldReturnPrice I π q + debit I π q at hb
  rw [sub_div] at hcount
  linarith only [hb, hp, hcount, hbalance]

end

end BFAbsolute.Cut
