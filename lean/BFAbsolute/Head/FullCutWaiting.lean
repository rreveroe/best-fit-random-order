import BFAbsolute.Head.FullCutE2

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

noncomputable section

/-- The actual E2 residue parameters furnished by the low-peak long cut. -/
structure ThirdE2Cut (I : Instance) (π : Order I) : Prop where
  fullPrice : totalPrice I (1 / 3) = 9
  tenBins : bins I π = 10
  twoOld : oldCount I π (1 / 3) = 2
  prefixPrice_eq : prefixPrice I π (1 / 3) = 3 / 2
  noOldReturn : oldReturnPrice I π (1 / 3) = 0
  halfDebit : debit I π (1 / 3) = 1 / 2

/-- Reusable hypotheses for the suffix waiting dynamics, starting at any
clock at or after the cut. Earlier old-bin core returns are permitted. -/
structure ThirdSuffixReady (I : Instance) (π : Order I) (start : ℕ) : Prop where
  cut_le : cutTime I π (1 / 3) ≤ start
  core_new : ∀ j : Fin I.n, start ≤ j.val → 1 / 3 < I.size (π j) →
    oldCount I π (1 / 3) ≤ destAt I π j
  new_units_le : ∀ b ∈ newIndices I π (1 / 3), binUnits I π (1 / 3) b I.n ≤ 2
  large_opens : ∀ j : Fin I.n, start ≤ j.val → 1 / 2 < I.size (π j) →
    target (stateAfter I π j.val) (I.size (π j)) = none

theorem thirdE2Cut_of_low_peak (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hopt : opt I = 6) (hB : bins I π = 10)
    (hmany : 2 ≤ oldCount I π (1 / 3)) (hlo : maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3) :
    ThirdE2Cut I π := by
  obtain ⟨hcount, hpre, hret, hdebit, _⟩ := full_third_six_long_low_peak I π hfull hopt hB hmany hlo
  exact ⟨hfull, hB, hcount, hpre, hret, hdebit⟩

/-- A suffix medium is waiting if it is the only receipt of its bin at that
clock. In particular, dust receipts cannot be hidden in the waiting state. -/
def ThirdWaitingAt (I : Instance) (π : Order I) (t : ℕ) (w : Fin I.n) : Prop :=
  cutTime I π (1 / 3) ≤ w.val ∧ w.val < t ∧
    (1 / 3 < I.size (π w) ∧ I.size (π w) ≤ 1 / 2) ∧ receipts I π (destAt I π w) t = {w}

theorem third_waiting_empty_at_cut (I : Instance) (π : Order I) :
    ¬ ∃ w, ThirdWaitingAt I π (cutTime I π (1 / 3)) w := by
  rintro ⟨w, ha, ht, _, _⟩
  omega

/-- A waiting medium cannot be in a bin already open at the cut: such a bin
has an earlier receipt, which would contradict the singleton. -/
theorem third_waiting_new_bin {I : Instance} {π : Order I} {t : ℕ} {w : Fin I.n}
    (hw : ThirdWaitingAt I π t w) : oldCount I π (1 / 3) ≤ destAt I π w := by
  by_contra! hold
  have hp := load_pos_of_lt I π (cutTime I π (1 / 3)) (destAt I π w) hold
  rw [load_eq_sum_receipts I π _ _ (cutTime_le I π (1 / 3))] at hp
  have hn : (receipts I π (destAt I π w) (cutTime I π (1 / 3))).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hp
    exact (lt_irrefl _) hp
  obtain ⟨i, hi⟩ := hn
  obtain ⟨hit, hid⟩ := mem_receipts.mp hi
  have hmem : i ∈ receipts I π (destAt I π w) t := mem_receipts.mpr
    ⟨hit.trans (hw.1.trans_lt hw.2.1), hid⟩
  rw [hw.2.2.2, Finset.mem_singleton] at hmem
  exact (not_lt_of_ge hw.1) (hmem ▸ hit)

/-- The slot is empty at any clock with no preceding new-bin suffix core. -/
theorem third_waiting_empty_of_no_prior_new_core {I : Instance} {π : Order I} {t : ℕ}
    (h : ∀ j : Fin I.n, cutTime I π (1 / 3) ≤ j.val → j.val < t → 1 / 3 < I.size (π j) →
      destAt I π j < oldCount I π (1 / 3)) : ¬ ∃ w, ThirdWaitingAt I π t w := by
  rintro ⟨w, hw⟩
  exact (not_le_of_gt (h w hw.1 hw.2.1 hw.2.2.1.1)) (third_waiting_new_bin hw)

private theorem third_waiting_load {I : Instance} {π : Order I} {t : ℕ} (ht : t ≤ I.n)
    {w : Fin I.n} (hw : ThirdWaitingAt I π t w) :
    load (stateAfter I π t) (destAt I π w) = I.size (π w) := by
  rw [load_eq_sum_receipts I π (destAt I π w) t ht, hw.2.2.2, Finset.sum_singleton]

private theorem third_waiting_exists_bin {I : Instance} {π : Order I} {t : ℕ} (ht : t ≤ I.n)
    {w : Fin I.n} (hw : ThirdWaitingAt I π t w) : destAt I π w < (stateAfter I π t).length :=
  (destAt_lt I π w).trans_le (length_mono_between I π (Nat.succ_le_of_lt hw.2.1) ht)

/-- Any two bare waiting media would have total load at most one, contrary to
strict separation of two distinct actual bins. -/
theorem third_waiting_unique {I : Instance} {π : Order I} {t : ℕ} (ht : t ≤ I.n)
    {u w : Fin I.n} (hu : ThirdWaitingAt I π t u) (hw : ThirdWaitingAt I π t w) : u = w := by
  by_contra hne
  have hidx : destAt I π u ≠ destAt I π w := by
    intro he
    have h := hu.2.2.2
    rw [he, hw.2.2.2] at h
    exact hne ((Finset.singleton_inj.mp h).symm)
  let a : Fin (stateAfter I π t).length := ⟨destAt I π u, third_waiting_exists_bin ht hu⟩
  let b : Fin (stateAfter I π t).length := ⟨destAt I π w, third_waiting_exists_bin ht hw⟩
  have hp := pair_load_gt_one I π t ht a b (fun h => hidx (congrArg Fin.val h))
  rw [← load_eq_get _ a, ← load_eq_get _ b] at hp
  change 1 < load (stateAfter I π t) (destAt I π u) + load (stateAfter I π t) (destAt I π w) at hp
  linarith only [hp, third_waiting_load ht hu, third_waiting_load ht hw, hu.2.2.1.2, hw.2.2.1.2]

private theorem receipts_succ_eq (I : Instance) (π : Order I) (b : ℕ) (j : Fin I.n) :
    receipts I π b (j.val + 1) =
      if b = destAt I π j then insert j (receipts I π b j.val) else receipts I π b j.val := by
  rw [receipts, positions_succ, Finset.filter_insert]
  rfl

private theorem preLoad_eq_zero_iff (I : Instance) (π : Order I) (j : Fin I.n) :
    preLoad I π j = 0 ↔ receipts I π (destAt I π j) j.val = ∅ := by
  rw [preLoad, load_eq_sum_receipts I π _ _ j.isLt.le]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hs := Finset.single_le_sum (fun k _ => (I.size_pos (π k)).le) hi
    rw [h] at hs
    exact (not_le_of_gt (I.size_pos (π i))) hs
  · intro h; rw [h, Finset.sum_empty]

private theorem preLoad_eq_zero_of_opens (I : Instance) (π : Order I) (j : Fin I.n)
    (h : target (stateAfter I π j.val) (I.size (π j)) = none) : preLoad I π j = 0 := by
  have hd : destAt I π j = (stateAfter I π j.val).length := by simp [destAt, h]
  rw [preLoad, hd]
  exact load_eq_zero_of_ge _ le_rfl

private theorem waiting_old_iff {I : Instance} {π : Order I} {j w : Fin I.n} (hne : w ≠ j) :
    ThirdWaitingAt I π (j.val + 1) w ↔
      ThirdWaitingAt I π j.val w ∧ destAt I π w ≠ destAt I π j := by
  constructor
  · rintro ⟨hb, ht, hm, hr⟩
    have hd : destAt I π w ≠ destAt I π j := by
      intro h
      have hh : j ∈ receipts I π (destAt I π w) (j.val + 1) :=
        mem_receipts.mpr ⟨Nat.lt_succ_self _, h⟩
      rw [hr, Finset.mem_singleton] at hh
      exact hne hh.symm
    rw [receipts_succ_eq, if_neg hd] at hr
    have hval : w.val ≠ j.val := fun he => hne (Fin.ext he)
    exact ⟨⟨hb, by omega, hm, hr⟩, hd⟩
  · rintro ⟨⟨hb, ht, hm, hr⟩, hd⟩
    exact ⟨hb, by omega, hm, by rw [receipts_succ_eq, if_neg hd, hr]⟩

private theorem waiting_self_iff {I : Instance} {π : Order I} {j : Fin I.n}
    (hj : cutTime I π (1 / 3) ≤ j.val) (hm : 1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2) :
    ThirdWaitingAt I π (j.val + 1) j ↔ preLoad I π j = 0 := by
  rw [preLoad_eq_zero_iff]
  constructor
  · intro h
    have hre := h.2.2.2
    rw [receipts_succ_eq, if_pos rfl] at hre
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hmem : i ∈ insert j (receipts I π (destAt I π j) j.val) := Finset.mem_insert_of_mem hi
    rw [hre, Finset.mem_singleton] at hmem
    exact (lt_irrefl j.val) (hmem ▸ (mem_receipts.mp hi).1)
  · intro h
    exact ⟨hj, Nat.lt_succ_self _, hm, by rw [receipts_succ_eq, if_pos rfl, h, Finset.insert_empty]⟩

private theorem ThirdE2Cut.bin_units_le {I : Instance} {π : Order I} (h : ThirdE2Cut I π)
    (b : ℕ) (hb : b ∈ newIndices I π (1 / 3)) : binUnits I π (1 / 3) b I.n ≤ 2 := by
  obtain ⟨c, _, _, _, _, _, hc, hall⟩ := full_third_E2_suffix_saturated I π h.fullPrice h.tenBins
    h.twoOld h.prefixPrice_eq h.noOldReturn h.halfDebit
  by_cases he : b = c
  · rw [he, hc]; omega
  · exact (hall b hb he).le

/-- The six-box residue supplies all of the reusable suffix hypotheses. -/
theorem ThirdE2Cut.suffix_ready {I : Instance} {π : Order I} (h : ThirdE2Cut I π) :
    ThirdSuffixReady I π (cutTime I π (1 / 3)) :=
  ⟨le_rfl, third_suffix_core_new I π h.noOldReturn, h.bin_units_le,
    full_third_E2_suffix_large_opens I π h.fullPrice h.tenBins h.twoOld h.prefixPrice_eq
      h.noOldReturn h.halfDebit⟩

private theorem third_core_units_pos (x : ℝ) (h : 1 / 3 < x) : 0 < priceUnits (1 / 3) x := by
  rw [priceUnits, if_neg (not_le.mpr h)]
  split <;> omega

private theorem third_three_cores_exceed_two (I : Instance) (π : Order I) {b : ℕ}
    {j k i : Fin I.n} (hj : j ∈ receipts I π b I.n) (hk : k ∈ receipts I π b I.n)
    (hi : i ∈ receipts I π b I.n) (hjk : j ≠ k) (hji : j ≠ i) (hki : k ≠ i)
    (hcj : 1 / 3 < I.size (π j)) (hck : 1 / 3 < I.size (π k)) (hci : 1 / 3 < I.size (π i)) :
    2 < binUnits I π (1 / 3) b I.n := by
  let u (a : Fin I.n) := priceUnits (1 / 3) (I.size (π a))
  have hsub : ({j, k, i} : Finset (Fin I.n)) ⊆ receipts I π b I.n := by
    simp [Finset.insert_subset_iff, hj, hk, hi]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := u) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp [hjk, hji]), Finset.sum_insert (by simpa using hki), Finset.sum_singleton] at hs
  change u j + (u k + u i) ≤ binUnits I π (1 / 3) b I.n at hs
  have hpj : 0 < u j := third_core_units_pos _ hcj
  have hpk : 0 < u k := third_core_units_pos _ hck
  have hpi : 0 < u i := third_core_units_pos _ hci
  omega

/-- If a suffix medium does not open a bin, the actual destination is a bare
waiting medium. The proof rules out three cores by saturation, and rules out
any first dust receipt after the opening medium by the cut definition. -/
theorem third_medium_joins_waiting {I : Instance} {π : Order I} {start : ℕ}
    (h : ThirdSuffixReady I π start)
    (j : Fin I.n) (hj : start ≤ j.val) (hmed : 1 / 3 < I.size (π j))
    (hload : preLoad I π j ≠ 0) :
    ∃ w, ThirdWaitingAt I π j.val w ∧ destAt I π w = destAt I π j := by
  classical
  let b := destAt I π j
  have hb₀ : oldCount I π (1 / 3) ≤ b := h.core_new j hj hmed
  have hb₁ : b < bins I π := (destAt_lt I π j).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)
  have hu := h.new_units_le b (Finset.mem_Ico.mpr ⟨hb₀, hb₁⟩)
  let S := receipts I π b I.n
  have hjS : j ∈ S := mem_receipts.mpr ⟨j.isLt, rfl⟩
  obtain ⟨w, hwS, hcore, hfirst⟩ := new_first_core I π (1 / 3) b hb₀ hb₁
  have hdw : b = destAt I π w := (mem_receipts.mp hwS).2
  have hwj : w < j := by
    apply lt_of_le_of_ne (hfirst j hjS)
    intro he
    have hr : receipts I π b j.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hit, hid⟩ := mem_receipts.mp hi
      exact (not_lt_of_ge (he ▸ hfirst i (mem_receipts.mpr ⟨i.isLt, hid⟩))) hit
    exact hload ((preLoad_eq_zero_iff I π j).2 hr)
  have hsmall : I.size (π w) ≤ 1 / 2 := by
    by_contra! hl
    exact third_no_large_and_other_core I π b hu w j hwS hjS (ne_of_lt hwj) hl hmed
  have hAfter := cut_le_of_new_bin_receipt I π (1 / 3) b hb₀ w hdw
  let T := receipts I π b j.val
  have hex : T = {w} := by
    by_contra hne
    have hwT : w ∈ T := mem_receipts.mpr ⟨hwj, hdw⟩
    have hnon : (T.erase w).Nonempty := by
      by_contra hn
      apply hne
      rw [← Finset.insert_erase hwT, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.insert_empty]
    let v := (T.erase w).min' hnon
    obtain ⟨hvw, hvT⟩ := Finset.mem_erase.mp (Finset.min'_mem (T.erase w) hnon)
    obtain ⟨hvj, hvd⟩ := mem_receipts.mp hvT
    have hvS : v ∈ S := mem_receipts.mpr ⟨v.isLt, hvd⟩
    have hwv : w < v := lt_of_le_of_ne (hfirst v hvS) (Ne.symm hvw)
    have hvdust : I.size (π v) ≤ 1 / 3 := by
      by_contra! hc
      exact (not_lt_of_ge hu) (third_three_cores_exceed_two I π hjS hwS hvS
        (ne_of_gt hwj) (ne_of_gt hvj) (Ne.symm hvw) hmed hcore hc)
    have hbefore : receipts I π b v.val = {w} := by
      ext i
      rw [mem_receipts, Finset.mem_singleton]
      constructor
      · rintro ⟨hit, hid⟩
        by_contra hiw
        have hiT : i ∈ T.erase w := Finset.mem_erase.mpr
          ⟨hiw, mem_receipts.mpr ⟨lt_trans hit hvj, hid⟩⟩
        exact (not_lt_of_ge (Finset.min'_le _ _ hiT)) hit
      · rintro rfl
        exact ⟨hwv, hdw⟩
    have hp := after_cut_no_low_dust I π (1 / 3) v
      (cut_le_of_new_bin_receipt I π (1 / 3) b hb₀ v hvd) hvdust
    rw [preLoad, ← hvd, load_eq_sum_receipts I π b v.val v.isLt.le, hbefore, Finset.sum_singleton] at hp
    exact (not_lt_of_ge hsmall) hp
  exact ⟨w, ⟨hAfter, hwj, ⟨hcore, hsmall⟩, hdw ▸ hex⟩, hdw.symm⟩

/-- The sole receipt of an actual waiting bin must be rejected by any arrival
that opens a bin, with exact fit ruled out. -/
theorem third_waiting_rejected_of_opens {I : Instance} {π : Order I} {j w : Fin I.n}
    (hw : ThirdWaitingAt I π j.val w)
    (hj : target (stateAfter I π j.val) (I.size (π j)) = none) :
    1 < I.size (π w) + I.size (π j) := by
  let b : Fin (stateAfter I π j.val).length := ⟨destAt I π w, third_waiting_exists_bin j.isLt.le hw⟩
  have hr := (target_eq_none_iff _ _).mp hj b
  rw [← load_eq_get _ b] at hr
  change 1 < load (stateAfter I π j.val) (destAt I π w) + I.size (π j) at hr
  rwa [third_waiting_load j.isLt.le hw] at hr

/-- When the waiting slot is empty, the next suffix medium opens a bin and
becomes the unique new bare waiter. -/
theorem third_medium_opens_when_empty {I : Instance} {π : Order I} {start : ℕ}
    (h : ThirdSuffixReady I π start) (j : Fin I.n) (hj : start ≤ j.val)
    (hm : 1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2)
    (hn : ¬ ∃ w, ThirdWaitingAt I π j.val w) :
    target (stateAfter I π j.val) (I.size (π j)) = none ∧
      ∀ w, ThirdWaitingAt I π (j.val + 1) w ↔ w = j := by
  have hz : preLoad I π j = 0 := by
    by_contra hne
    obtain ⟨w, hw, _⟩ := third_medium_joins_waiting h j hj hm.1 hne
    exact hn ⟨w, hw⟩
  refine ⟨target_none_of_preLoad_zero I π j hz, fun w => ⟨?_, ?_⟩⟩
  · intro hw
    by_contra hne
    exact hn ⟨w, ((waiting_old_iff hne).1 hw).1⟩
  · rintro rfl
    exact (waiting_self_iff (h.cut_le.trans hj) hm).2 hz

/-- When a bare medium waits, the next suffix medium enters its actual bin,
consuming the waiter. The two items fit even at equality. -/
theorem third_medium_pairs_when_waiting {I : Instance} {π : Order I} {start : ℕ}
    (h : ThirdSuffixReady I π start) (j : Fin I.n) (hj : start ≤ j.val)
    (hm : 1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2) {w : Fin I.n}
    (hw : ThirdWaitingAt I π j.val w) :
    destAt I π j = destAt I π w ∧ ¬ ∃ v, ThirdWaitingAt I π (j.val + 1) v := by
  have hn : target (stateAfter I π j.val) (I.size (π j)) ≠ none := by
    intro he
    linarith only [third_waiting_rejected_of_opens hw he, hm.2, hw.2.2.1.2]
  have hload : preLoad I π j ≠ 0 := fun hz => hn (target_none_of_preLoad_zero I π j hz)
  obtain ⟨v, hv, hd⟩ := third_medium_joins_waiting h j hj hm.1 hload
  have he := third_waiting_unique j.isLt.le hv hw
  have hdest : destAt I π w = destAt I π j := he ▸ hd
  refine ⟨hdest.symm, ?_⟩
  rintro ⟨u, hu⟩
  by_cases heq : u = j
  · subst u; exact hload ((waiting_self_iff (h.cut_le.trans hj) hm).1 hu)
  · obtain ⟨huOld, hne⟩ := (waiting_old_iff heq).1 hu
    exact hne ((congrArg (destAt I π) (third_waiting_unique j.isLt.le huOld hw)).trans hdest)

private theorem waiting_preserved_of_nonmedium {I : Instance} {π : Order I} {j : Fin I.n}
    (hnm : ¬ (1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2))
    (hne : ∀ w, ThirdWaitingAt I π j.val w → destAt I π w ≠ destAt I π j) (w : Fin I.n) :
    ThirdWaitingAt I π (j.val + 1) w ↔ ThirdWaitingAt I π j.val w := by
  by_cases he : w = j
  · subst w
    exact ⟨fun h => (hnm h.2.2.1).elim, fun h => (lt_irrefl _ h.2.1).elim⟩
  · exact (waiting_old_iff he).trans (and_iff_left_of_imp (hne w))

/-- After the cut, a dust arrival cannot disturb a bare waiting bin. -/
theorem third_waiting_preserved_by_dust {I : Instance} {π : Order I} (j : Fin I.n)
    (hj : cutTime I π (1 / 3) ≤ j.val) (hd : I.size (π j) ≤ 1 / 3) (w : Fin I.n) :
    ThirdWaitingAt I π (j.val + 1) w ↔ ThirdWaitingAt I π j.val w := by
  apply waiting_preserved_of_nonmedium (fun h => (not_lt_of_ge hd) h.1) _ w
  intro v hv hdest
  have hp := after_cut_no_low_dust I π (1 / 3) j hj hd
  rw [preLoad, ← hdest, third_waiting_load j.isLt.le hv] at hp
  exact (not_lt_of_ge hv.2.2.1.2) hp

/-- Each suffix large opens its own bin. It must reject the current bare
waiting medium, if there is one, and does not change the waiting slot. -/
theorem third_large_waiting_step {I : Instance} {π : Order I} {start : ℕ}
    (h : ThirdSuffixReady I π start) (j : Fin I.n) (hj : start ≤ j.val) (hl : 1 / 2 < I.size (π j)) :
    (∀ w, ThirdWaitingAt I π j.val w → 1 < I.size (π w) + I.size (π j)) ∧
      ∀ w, ThirdWaitingAt I π (j.val + 1) w ↔ ThirdWaitingAt I π j.val w := by
  have ho := h.large_opens j hj hl
  refine ⟨fun _ hw => third_waiting_rejected_of_opens hw ho, ?_⟩
  apply waiting_preserved_of_nonmedium (fun hm => (not_lt_of_ge hm.2) hl)
  intro w hw hd
  have hp := preLoad_eq_zero_of_opens I π j ho
  rw [preLoad, ← hd, third_waiting_load j.isLt.le hw] at hp
  exact (ne_of_gt (I.size_pos (π w))) hp

end

end BFAbsolute.Head
