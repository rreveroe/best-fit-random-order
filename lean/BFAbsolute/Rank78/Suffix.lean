import BFAbsolute.Rank78.Base
import BFAbsolute.Cut.Return

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

private def newBins (I : Instance) (π : Order I) (t : ℕ) : Finset ℕ :=
  Finset.Ico (stateAfter I π t).length (bins I π)

private def suffixPositions (I : Instance) (t : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => t ≤ j.val

private def newPositions (I : Instance) (π : Order I) (t : ℕ) : Finset (Fin I.n) :=
  (suffixPositions I t).filter fun j => (stateAfter I π t).length ≤ destAt I π j

private def receiptUnits (I : Instance) (π : Order I) (S : Finset (Label I)) (b : ℕ) : ℕ :=
  ∑ j ∈ receipts I π b I.n, netUnits I S (π j)

private def lowNewBins (I : Instance) (π : Order I) (S : Finset (Label I)) (t : ℕ) : Finset ℕ :=
  (newBins I π t).filter fun b => receiptUnits I π S b < 2

private theorem receipt_after (I : Instance) (π : Order I) {t b : ℕ} (ht : t ≤ I.n)
    (hb : (stateAfter I π t).length ≤ b) (j : Fin I.n) (hj : b = destAt I π j) :
    t ≤ j.val := by
  by_contra! hl
  have hmon := length_mono_between I π (by omega : j.val + 1 ≤ t) ht
  have hd := destAt_lt I π j
  omega

/-- The no-unpaid-low-receipt condition freezes a low bin in the absence of
paid receipts to that bin. The start time need not be the original cut. -/
private theorem load_fixed (I : Instance) (π : Order I) (S : Finset (Label I))
    (t : ℕ) (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j)
    (b : ℕ) (hlow : load (stateAfter I π t) b ≤ 1 / 2)
    (u : ℕ) (htu : t ≤ u) (hu : u ≤ I.n)
    (hunpaid : ∀ j : Fin I.n, t ≤ j.val → j.val < u → b = destAt I π j → netUnits I S (π j) = 0) :
    load (stateAfter I π u) b = load (stateAfter I π t) b := by
  induction u with
  | zero => rw [Nat.eq_zero_of_le_zero htu]
  | succ u ih =>
    by_cases he : u + 1 = t
    · rw [he]
    have htu' : t ≤ u := by omega
    let j : Fin I.n := ⟨u, by omega⟩
    have hp := ih htu' (by omega) (fun i hi hi' hd => hunpaid i hi (by omega) hd)
    have hne : b ≠ destAt I π j := by
      intro hd
      have h := hcut j htu' (hunpaid j htu' (Nat.lt_succ_self u) hd)
      change 1 / 2 < load (stateAfter I π u) (destAt I π j) at h
      rw [← hd, hp] at h
      exact (not_lt_of_ge hlow) h
    change load (stateAfter I π (j.val + 1)) b = _
    rw [load_succ, if_neg hne, add_zero]
    exact hp

private theorem first_paid (I : Instance) (π : Order I) (S : Finset (Label I))
    (t : ℕ) (ht : t ≤ I.n)
    (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j)
    (b : ℕ) (hb : b ∈ newBins I π t) :
    ∃ j ∈ receipts I π b I.n, preLoad I π j = 0 ∧ 0 < netUnits I S (π j) := by
  obtain ⟨hb₀, hb₁⟩ := Finset.mem_Ico.mp hb
  let R := receipts I π b I.n
  have hR : R.Nonempty := by
    by_contra h
    have hp := load_pos_of_lt I π I.n b hb₁
    rw [load_eq_sum_receipts I π b I.n le_rfl] at hp
    change 0 < ∑ i ∈ R, I.size (π i) at hp
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hp
    exact (lt_irrefl 0) hp
  let j := R.min' hR
  have hj : j ∈ R := Finset.min'_mem _ _
  have hd := (mem_receipts.mp hj).2
  have hzero : preLoad I π j = 0 := by
    have he : receipts I π b j.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hlt, hdest⟩ := mem_receipts.mp hi
      have hi' : i ∈ R := mem_receipts.mpr ⟨i.isLt, hdest⟩
      exact (not_lt_of_ge (Finset.min'_le R i hi')) hlt
    rw [preLoad, ← hd, load_eq_sum_receipts I π b j.val j.isLt.le, he, Finset.sum_empty]
  refine ⟨j, hj, hzero, Nat.pos_of_ne_zero ?_⟩
  intro h
  have hh := hcut j (receipt_after I π ht hb₀ j hd) h
  rw [hzero] at hh
  norm_num at hh

private theorem low_new_witness (I : Instance) (π : Order I) (S : Finset (Label I))
    (hS : MarkedSet I S) (t : ℕ) (ht : t ≤ I.n)
    (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j)
    (b : ℕ) (hb : b ∈ lowNewBins I π S t) :
    ∃ j : Fin I.n, t ≤ j.val ∧ preLoad I π j = 0 ∧ I.size (π j) ≤ 1 / 2 ∧
      load (stateAfter I π I.n) b ≤ 1 / 2 := by
  obtain ⟨hb', hprice⟩ := Finset.mem_filter.mp hb
  obtain ⟨j, hj, hzero, hp⟩ := first_paid I π S t ht hcut b hb'
  have hd := (mem_receipts.mp hj).2
  have hafter := receipt_after I π ht (Finset.mem_Ico.mp hb').1 j hd
  have hsingle : netUnits I S (π j) ≤ receiptUnits I π S b :=
    Finset.single_le_sum (f := fun a => netUnits I S (π a)) (fun _ _ => Nat.zero_le _) hj
  have hone : netUnits I S (π j) = 1 := by omega
  have hhalf : I.size (π j) ≤ 1 / 2 := by
    by_contra! hbig
    have hn : π j ∉ S := fun hm => (not_lt_of_ge (hS _ hm).2) hbig
    have hq : ¬ I.size (π j) ≤ (1 / 4 : ℝ) := by linarith
    rw [netUnits, if_neg hn] at hone
    change priceUnits (1 / 4) (I.size (π j)) = 1 at hone
    unfold priceUnits at hone
    rw [if_neg hq, if_neg (not_le_of_gt hbig)] at hone
    omega
  have hunpaid (i : Fin I.n) (hi : i ∈ receipts I π b I.n) (hij : i ≠ j) :
      netUnits I S (π i) = 0 := by
    have hsub : ({j, i} : Finset (Fin I.n)) ⊆ receipts I π b I.n := by
      simp [Finset.insert_subset_iff, hj, hi]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => netUnits I S (π k))
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using Ne.symm hij), Finset.sum_singleton, hone] at hsum
    change 1 + netUnits I S (π i) ≤ receiptUnits I π S b at hsum
    omega
  have hstep : load (stateAfter I π (j.val + 1)) b = I.size (π j) := by
    have he := load_succ I π j b
    have hz : load (stateAfter I π j.val) b = 0 := by simpa only [hd, preLoad] using hzero
    rw [hz, if_pos hd, zero_add] at he
    exact he
  have hfixed := load_fixed I π S (j.val + 1)
    (fun i hi => hcut i (by omega)) b (by rw [hstep]; exact hhalf)
    I.n (Nat.succ_le_of_lt j.isLt) le_rfl
    (fun i hi _ hdest => hunpaid i (mem_receipts.mpr ⟨i.isLt, hdest⟩) (by
      intro hij
      subst i
      omega))
  refine ⟨j, hafter, hzero, hhalf, ?_⟩
  rwa [hfixed, hstep]

private theorem low_new_card_le_one (I : Instance) (π : Order I) (S : Finset (Label I))
    (hS : MarkedSet I S) (t : ℕ) (ht : t ≤ I.n)
    (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j) :
    (lowNewBins I π S t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb c hc
  by_contra hne
  obtain ⟨_, _, _, _, hbl⟩ := low_new_witness I π S hS t ht hcut b hb
  obtain ⟨_, _, _, _, hcl⟩ := low_new_witness I π S hS t ht hcut c hc
  let bi : Fin (bins I π) := ⟨b, (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2⟩
  let ci : Fin (bins I π) := ⟨c, (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2⟩
  have hpair := pair_load_gt_one I π I.n le_rfl bi ci (fun h => hne (congrArg Fin.val h))
  have hbl' : (stateAfter I π I.n).get bi ≤ 1 / 2 := (load_eq_get _ bi) ▸ hbl
  have hcl' : (stateAfter I π I.n).get ci ≤ 1 / 2 := (load_eq_get _ ci) ▸ hcl
  linarith

private theorem new_units_sum (I : Instance) (π : Order I) (S : Finset (Label I))
    (t : ℕ) (ht : t ≤ I.n) :
    (∑ b ∈ newBins I π t, receiptUnits I π S b) = ∑ j ∈ newPositions I π t, netUnits I S (π j) := by
  classical
  have hg (j : Fin I.n) (hj : j ∈ newPositions I π t) : destAt I π j ∈ newBins I π t :=
    Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,
      (destAt_lt I π j).trans_le (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg (fun j => netUnits I S (π j))]
  apply Finset.sum_congr rfl
  intro b hb
  have hb₀ := (Finset.mem_Ico.mp hb).1
  have he : receipts I π b I.n = (newPositions I π t).filter (fun j => destAt I π j = b) := by
    ext j
    simp only [mem_receipts, j.isLt, true_and, newPositions, suffixPositions, Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro hd
      exact ⟨⟨receipt_after I π ht hb₀ j hd, hd ▸ hb₀⟩, hd.symm⟩
    · exact fun h => h.2.symm
  rw [receiptUnits, he]

private theorem new_bill (I : Instance) (π : Order I) (S : Finset (Label I))
    (t : ℕ) (ht : t ≤ I.n)
    (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j) :
    2 * (bins I π - (stateAfter I π t).length) ≤
      (∑ j ∈ newPositions I π t, netUnits I S (π j)) + (lowNewBins I π S t).card := by
  have hl (b : ℕ) (hb : b ∈ newBins I π t) :
      2 ≤ receiptUnits I π S b + if receiptUnits I π S b < 2 then 1 else 0 := by
    obtain ⟨j, hj, _, hpos⟩ := first_paid I π S t ht hcut b hb
    have hle : netUnits I S (π j) ≤ receiptUnits I π S b :=
      Finset.single_le_sum (f := fun a => netUnits I S (π a)) (fun _ _ => Nat.zero_le _) hj
    split <;> omega
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_filter,
    new_units_sum I π S t ht] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at hs
  change (newBins I π t).card * 2 ≤ _ + (lowNewBins I π S t).card at hs
  rw [newBins, Nat.card_Ico, Nat.mul_comm] at hs
  exact hs

/-- Two units pay for each new bin, with at most one unpaid unit. -/
theorem suffix_bill (I : Instance) (π : Order I) (S : Finset (Label I)) (hS : MarkedSet I S)
    (t : ℕ) (ht : t ≤ I.n)
    (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j) :
    2 * (bins I π - (stateAfter I π t).length) ≤
      (∑ j : Fin I.n with t ≤ j.val, netUnits I S (π j)) + 1 := by
  have hbill := new_bill I π S t ht hcut
  have hc := low_new_card_le_one I π S hS t ht hcut
  have hle : (∑ j ∈ newPositions I π t, netUnits I S (π j)) ≤
      ∑ j ∈ suffixPositions I t, netUnits I S (π j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  change 2 * (bins I π - (stateAfter I π t).length) ≤
    (∑ j ∈ suffixPositions I t, netUnits I S (π j)) + 1
  omega

/-- An old low bin removes the debit: either its competitors all pay, or a
paid old receipt supplies the missing unit. -/
theorem suffix_bill_of_low (I : Instance) (π : Order I) (S : Finset (Label I)) (hS : MarkedSet I S)
    (t : ℕ) (ht : t ≤ I.n)
    (hcut : ∀ j : Fin I.n, t ≤ j.val → netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j)
    (hlow : ∃ b : Fin (stateAfter I π t).length, (stateAfter I π t).get b ≤ 1 / 2) :
    2 * (bins I π - (stateAfter I π t).length) ≤ ∑ j : Fin I.n with t ≤ j.val, netUnits I S (π j) := by
  classical
  obtain ⟨b, hb⟩ := hlow
  change 2 * (bins I π - (stateAfter I π t).length) ≤ ∑ j ∈ suffixPositions I t, netUnits I S (π j)
  let paidOld := (suffixPositions I t).filter fun j =>
    destAt I π j < (stateAfter I π t).length ∧ 0 < netUnits I S (π j)
  by_cases hp : paidOld.Nonempty
  · let j := paidOld.min' hp
    have hj : j ∈ paidOld := Finset.min'_mem _ _
    obtain ⟨hjs, hjd, hjp⟩ := Finset.mem_filter.mp hj
    have hnot : j ∉ newPositions I π t := fun h =>
      (not_le_of_gt hjd) (Finset.mem_filter.mp h).2
    have hsub : insert j (newPositions I π t) ⊆ suffixPositions I t := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hjs
      · exact (Finset.mem_filter.mp hi).1
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => netUnits I S (π i))
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hnot] at hs
    change netUnits I S (π j) + (∑ i ∈ newPositions I π t, netUnits I S (π i)) ≤
      ∑ i ∈ suffixPositions I t, netUnits I S (π i) at hs
    have hbill := new_bill I π S t ht hcut
    have hc := low_new_card_le_one I π S hS t ht hcut
    omega
  · have hempty : lowNewBins I π S t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨j, hjt, hjz, hjhalf, _⟩ := low_new_witness I π S hS t ht hcut c hc
      have hf := load_fixed I π S t hcut b.val (by rw [load_eq_get _ b]; exact hb)
        j.val hjt j.isLt.le (fun i hi _ hd => by
          by_contra hn
          apply hp
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
            hd ▸ b.isLt, Nat.pos_of_ne_zero hn⟩⟩)
      let bi : Fin (stateAfter I π j.val).length :=
        ⟨b.val, b.isLt.trans_le (length_mono_between I π hjt j.isLt.le)⟩
      have hre := (target_eq_none_iff _ _).mp (target_none_of_preLoad_zero I π j hjz) bi
      change load (stateAfter I π j.val) bi.val = load (stateAfter I π t) b.val at hf
      rw [load_eq_get _ bi, load_eq_get _ b] at hf
      linarith
    have hbill := new_bill I π S t ht hcut
    simp only [hempty, Finset.card_empty, Nat.add_zero] at hbill
    exact hbill.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _))

/-- If there is no cut event, the whole run is billed using the suffix bound. -/
theorem suffix_bill_empty (I : Instance) (π : Order I) (S : Finset (Label I)) (hS : MarkedSet I S)
    (hcut : ∀ j : Fin I.n, netUnits I S (π j) = 0 → 1 / 2 < preLoad I π j) :
    2 * bins I π ≤ (∑ j : Fin I.n, netUnits I S (π j)) + 1 := by
  simpa [stateAfter, runFrom] using suffix_bill I π S hS 0 (Nat.zero_le _) (fun j _ => hcut j)

end

end BFAbsolute.Rank78
