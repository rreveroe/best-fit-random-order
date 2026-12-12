import BFAbsolute.Cut.Price
import BFAbsolute.Cut.Trace

namespace BFAbsolute.Cut

open BFShared

/-- The positions received by an actual bin in an original-clock prefix. -/
noncomputable def receipts (I : Instance) (π : Order I) (b t : ℕ) : Finset (Fin I.n) :=
  (positions I t).filter fun j => b = destAt I π j

@[simp] theorem mem_receipts {I : Instance} {π : Order I} {b t : ℕ} {j : Fin I.n} :
    j ∈ receipts I π b t ↔ j.val < t ∧ b = destAt I π j := by simp [receipts]

/-- The price of one bin up to time `t`, in half-units. -/
noncomputable def binUnits (I : Instance) (π : Order I) (q : ℝ) (b t : ℕ) : ℕ :=
  ∑ j ∈ receipts I π b t, priceUnits q (I.size (π j))

theorem load_eq_sum_receipts (I : Instance) (π : Order I) (b t : ℕ) (ht : t ≤ I.n) :
    load (stateAfter I π t) b = ∑ j ∈ receipts I π b t, I.size (π j) := by
  rw [receipts, Finset.sum_filter]
  exact load_eq_receipts I π b t ht

private theorem receipts_nonempty (I : Instance) (π : Order I) (b : ℕ) (hb : b < bins I π) :
    (receipts I π b I.n).Nonempty := by
  by_contra h
  have hp := load_pos_of_lt I π I.n b hb
  rw [load_eq_sum_receipts I π b I.n le_rfl, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hp
  exact (lt_irrefl 0) hp

theorem cut_le_of_new_bin_receipt (I : Instance) (π : Order I) (q : ℝ) (b : ℕ)
    (hb : (stateAfter I π (cutTime I π q)).length ≤ b) (j : Fin I.n) (hj : b = destAt I π j) :
    cutTime I π q ≤ j.val := by
  by_contra! hl
  have hmon := length_mono_between I π (by omega : j.val + 1 ≤ cutTime I π q) (cutTime_le I π q)
  have hd := destAt_lt I π j
  omega

private theorem prefix_no_receipts (I : Instance) (π : Order I) (b t : ℕ)
    (h : ∀ j : Fin I.n, j.val < t → b ≠ destAt I π j) : receipts I π b t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  exact h j (mem_receipts.mp hj).1 (mem_receipts.mp hj).2

private theorem priceUnits_pos_of_core (q x : ℝ) (hx : q < x) : 0 < priceUnits q x := by
  unfold priceUnits
  simp only [if_neg (not_le.mpr hx)]
  split <;> omega

/-- The first receipt of a bin not open at the cut has preload zero and must be a core. -/
theorem new_first_core (I : Instance) (π : Order I) (q : ℝ) (b : ℕ)
    (hb : (stateAfter I π (cutTime I π q)).length ≤ b) (hfinal : b < bins I π) :
    ∃ j ∈ receipts I π b I.n, q < I.size (π j) ∧
      ∀ i ∈ receipts I π b I.n, j ≤ i := by
  let s := receipts I π b I.n
  have he : s.Nonempty := receipts_nonempty I π b hfinal
  let j := s.min' he
  have hj : j ∈ s := Finset.min'_mem _ _
  have hmin (i : Fin I.n) (hi : i ∈ s) : j ≤ i := Finset.min'_le _ _ hi
  have hb' := (mem_receipts.mp hj).2
  have hafter := cut_le_of_new_bin_receipt I π q b hb j hb'
  have hzero : preLoad I π j = 0 := by
    rw [preLoad, ← hb', load_eq_sum_receipts I π b j.val j.isLt.le]
    have hn (i : Fin I.n) (hi : i.val < j.val) (hd : b = destAt I π i) : False := by
      have hle := hmin i (mem_receipts.mpr ⟨i.isLt, hd⟩)
      exact (not_lt_of_ge hle) hi
    rw [prefix_no_receipts I π b _ hn, Finset.sum_empty]
  refine ⟨j, hj, lt_of_not_ge ?_, hmin⟩
  intro hd
  have h := after_cut_no_low_dust I π q j hafter hd
  rw [hzero] at h
  norm_num at h

/-- Any new bin with less than two price units consists of a single medium item. -/
theorem new_bare_medium_of_units_lt_two (I : Instance) (π : Order I) (q : ℝ) (b : ℕ)
    (hb : (stateAfter I π (cutTime I π q)).length ≤ b) (hfinal : b < bins I π)
    (hprice : binUnits I π q b I.n < 2) :
    ∃ j : Fin I.n, q < I.size (π j) ∧ I.size (π j) ≤ 1 / 2 ∧ receipts I π b I.n = {j} ∧
      load (stateAfter I π I.n) b = I.size (π j) := by
  obtain ⟨j, hj, hcore, hmin⟩ := new_first_core I π q b hb hfinal
  let s := receipts I π b I.n
  change j ∈ s at hj
  have hprice' : ∑ i ∈ s, priceUnits q (I.size (π i)) < 2 := hprice
  have hub (i : Fin I.n) (hi : i ∈ s) : priceUnits q (I.size (π i)) < 2 :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (priceUnits q (I.size (π i)))) hi).trans_lt hprice'
  have hpos := priceUnits_pos_of_core q _ hcore
  have hpj : priceUnits q (I.size (π j)) = 1 := by have h := hub j hj; omega
  have hm : I.size (π j) ≤ 1 / 2 := by
    unfold priceUnits at hpj
    split_ifs at hpj <;> omega
  have hdust (i : Fin I.n) (hi : i ∈ s) (hne : i ≠ j) : I.size (π i) ≤ q := by
    by_contra! hc
    have h2 : ({j, i} : Finset (Fin I.n)) ⊆ s := by simp [Finset.insert_subset_iff, hj, hi]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => priceUnits q (I.size (π i)))
      h2 (fun i _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton, hpj] at hle
    have hp := priceUnits_pos_of_core q _ hc
    change 1 + priceUnits q (I.size (π i)) ≤ ∑ i ∈ s, priceUnits q (I.size (π i)) at hle
    omega
  have hs : s = {j} := by
    by_contra hne
    have hn : (s.erase j).Nonempty := by
      by_contra h
      apply hne
      rw [← Finset.insert_erase hj, Finset.not_nonempty_iff_eq_empty.mp h, Finset.insert_empty]
    let k := (s.erase j).min' hn
    have hk := Finset.mem_erase.mp (Finset.min'_mem (s.erase j) hn)
    have hjk : j < k := lt_of_le_of_ne (hmin k hk.2) (Ne.symm hk.1)
    have he : receipts I π b k.val = {j} := by
      ext i
      rw [mem_receipts, Finset.mem_singleton]
      constructor
      · intro ⟨hlt, hd⟩
        by_contra hneq
        have hmem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hneq, mem_receipts.mpr ⟨i.isLt, hd⟩⟩
        exact (not_lt_of_ge (Finset.min'_le _ _ hmem)) hlt
      · rintro rfl
        exact ⟨hjk, (mem_receipts.mp hj).2⟩
    have hdb := (mem_receipts.mp hk.2).2
    have ha := cut_le_of_new_bin_receipt I π q b hb k hdb
    have h := after_cut_no_low_dust I π q k ha (hdust k hk.2 hk.1)
    rw [preLoad, ← hdb, load_eq_sum_receipts I π b k.val k.isLt.le, he, Finset.sum_singleton] at h
    exact (not_lt_of_ge hm) h
  refine ⟨j, hcore, hm, hs, ?_⟩
  rw [load_eq_sum_receipts I π b I.n le_rfl]
  change (∑ i ∈ s, I.size (π i)) = I.size (π j)
  rw [hs, Finset.sum_singleton]

theorem new_low_units_unique (I : Instance) (π : Order I) (q : ℝ) (i j : Fin (bins I π))
    (hi : (stateAfter I π (cutTime I π q)).length ≤ i.val) (hj : (stateAfter I π (cutTime I π q)).length ≤ j.val)
    (h1 : binUnits I π q i.val I.n < 2) (h2 : binUnits I π q j.val I.n < 2) : i = j := by
  by_contra h
  obtain ⟨x, _, hx, _, hxi⟩ := new_bare_medium_of_units_lt_two I π q i.val hi i.isLt h1
  obtain ⟨y, _, hy, _, hyj⟩ := new_bare_medium_of_units_lt_two I π q j.val hj j.isLt h2
  rw [load_eq_get _ i] at hxi
  rw [load_eq_get _ j] at hyj
  have hp := pair_load_gt_one I π I.n le_rfl i j h
  linarith

end BFAbsolute.Cut
