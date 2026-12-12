import BFAbsolute.Head.DosaSgallClassCountsActual
import BFAbsolute.Head.DosaSgallSevenTrace

/-! Appendix E.4, with the restricted parity argument on the actual classes. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- The volume and class geometry forced by an OPT-seven violation. -/
structure SevenViolationShape : Prop where
  count : bins I π = 12
  regular : s.regularBins.card = 5
  charged : s.hBins.card = 7
  noBig : s.bigBins = ∅
  noFreaky : s.freakyBins = ∅
  light : ∀ b ∈ s.hBins, bfLoad I π b < 2 / 3
  pairCap : ∀ b c : Fin (bins I π), b ≠ c → bfLoad I π b + bfLoad I π c < 3 / 2

/-- E.4's initial shape, using the actual 4.5 counts and 4.4(v). -/
theorem seven_violation_shape (hN : s.NormalizedClassTrace) (hk : opt I = 7)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) : s.SevenViolationShape := by
  classical
  let S := s.commonBins ∪ s.bigBins
  have hB : 12 ≤ bins I π := by omega
  have hOver : (17 / 10 : ℝ) * opt I + 1 / 10 ≤ bins I π := by
    rw [hk]
    norm_num
    exact_mod_cast hB
  have hR' := s.regular_count_actual hN hk.ge hbad 1 le_rfl hOver
  rw [hk] at hR'
  norm_num at hR'
  have hR : 5 ≤ s.regularBins.card := by exact_mod_cast hR'
  have hdis : Disjoint s.hBins S := by
    apply Finset.disjoint_union_right.mpr
    exact ⟨(Finset.disjoint_union_left.mp s.hBins_big_common_disjoint).1, s.hBins_big_disjoint⟩
  have hcover : s.hBins ∪ S = Finset.univ := by
    simpa only [S, Finset.union_assoc, Finset.union_comm s.bigBins s.commonBins] using s.classBins_union
  have hcompl : Finset.univ \ S = s.hBins := by
    rw [← hcover, Finset.union_sdiff_cancel_right hdis]
  have hVol := seven_violation_volume_restrictions I π hk hB S s.regularBins
    (s.regularBins_subset_common.trans Finset.subset_union_left) hR
    (by rw [hcompl]; exact s.five_hBins_of_violation hk.ge hbad)
    (by rw [hcompl, ← hk]; exact s.hBins_card_le_opt)
    (s.regular_big_subset_volume hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal))
  rw [hcompl] at hVol
  obtain ⟨h12, h7, hlight, hcap⟩ := hVol
  have hc := s.classBins_card
  have hr := s.regular_freaky_card
  refine ⟨h12, by omega, h7, Finset.card_eq_zero.mp (by omega),
    Finset.card_eq_zero.mp (by omega), hlight, hcap⟩

private theorem assembly_mono (b : Fin (bins I π)) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b.val ≤ load (stateAfter I π u) b.val := by
  rw [load_eq_sum_receipts I π b.val t (htu.trans hu), load_eq_sum_receipts I π b.val u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

private theorem assembly_final {b : Fin (bins I π)} {j : Fin I.n} (hr : RefusesAt I π b j) :
    1 < bfLoad I π b + I.size (π j) :=
  hr.trans_le (add_le_add_right (assembly_mono b j.isLt.le le_rfl) _)

private theorem regular_pair_refusals {P B : Fin (bins I π)}
    (hP : P ∈ s.regularBins) (hB : B ∈ s.regularBins) (hlt : P < B)
    (hn : (receipts I π B.val I.n).card ≠ 1) :
    RefusesAt I π P (binOpener I π B) ∧ RefusesAt I π P (binSecond I π B hn) := by
  have hop := binOpener_opens I π B
  let p : Fin (stateAfter I π (binOpener I π B).val).length := ⟨P.val, hop.2.symm ▸ hlt⟩
  refine ⟨?_, ?_⟩
  · simpa only [RefusesAt, ← load_eq_get] using (target_eq_none_iff _ _).mp hop.1 p
  · exact (s.regular_opening_refusal_branch (s.regularBins_subset_common hP) hB hlt hn).elim
      (fun hs => (binOpeningPair_refused I π B P hn hlt hs).2) id

private theorem regular_not_singleton {B : Fin (bins I π)} (hB : B ∈ s.regularBins) :
    (receipts I π B.val I.n).card ≠ 1 := ((s.mem_commonBins B).mp (s.regularBins_subset_common hB)).1

private theorem assembly_two_receipts {B : Fin (bins I π)}
    (ht : (receipts I π B.val I.n).card = 2) (hn : (receipts I π B.val I.n).card ≠ 1) :
    receipts I π B.val I.n = {binOpener I π B, binSecond I π B hn} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨binOpener_mem I π B,
      Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (binSecond_mem_erase I π B hn))⟩
  · rw [ht]; simp [(binOpener_lt_binSecond I π B hn).ne]

private theorem seven_H_disjoint : Disjoint s.regularBins s.hBins :=
  (Finset.disjoint_union_left.mp s.hBins_big_common_disjoint).1.symm.mono_left
    s.regularBins_subset_common

private theorem seven_row_witness (hS : s.SevenViolationShape) (hk : opt I = 7)
    (r : Fin (opt I)) : ∃ D ∈ s.hBins, s.assignment (π (binOpener I π D)) = r := by
  classical
  let f (b : Fin (bins I π)) := s.assignment (π (binOpener I π b))
  have hi : Set.InjOn f s.hBins := by
    intro b hb c hc he
    have he' := s.hItem_unique_in_optRow (s.hBins_opener_isH hb) (s.hBins_opener_isH hc) he
    simpa only [finalDest_binOpener] using congrArg (finalDest I π) (π.injective he')
  have he : s.hBins.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hi, hS.charged, Finset.card_univ, Fintype.card_fin, hk]
  exact Finset.mem_image.mp (he.symm ▸ Finset.mem_univ r)

private theorem seven_minimum_H (hS : s.SevenViolationShape) : ∃ m : ℝ, m ≤ 1 / 2 ∧
    (∀ a, IsHItem I.size s.d0 s.f1 a → m ≤ I.size a) ∧
    (7 / 2 : ℝ) + 5 * (1 / 2 - m) ≤ ∑ b ∈ s.hBins, bfLoad I π b := by
  cases hd : s.d0 with
  | none =>
    refine ⟨1 / 2, le_rfl, ?_, ?_⟩
    · intro a ha
      rcases ha with hs | ⟨hs, _⟩
      · simp at hs
      · exact hs.le
    · have h := sum_actual_load_gt_half_card I π s.hBins (by rw [hS.charged]; decide)
      change (s.hBins.card : ℝ) / 2 < ∑ b ∈ s.hBins, bfLoad I π b at h
      norm_num [hS.charged] at h ⊢
      exact h.le
  | some d =>
    have hs := s.d0_small d hd
    refine ⟨I.size d, hs, ?_, ?_⟩
    · intro a ha
      rcases ha with h | ⟨h, _⟩
      · rw [← Option.some.inj h]
      · exact hs.trans h.le
    · have h := s.hBins_load_of_d0 hd
      norm_num [hS.charged] at h
      exact h

/-- Actual arrivals in two-receipt regular bins after the first regular bin. -/
noncomputable def sevenLaterTwoItems : Finset (Fin I.n) := by
  classical
  exact Finset.univ.filter fun j => finalDest I π j ∈ s.regularBins ∧
    (receipts I π (finalDest I π j).val I.n).card = 2 ∧
    ∃ P ∈ s.regularBins, P < finalDest I π j

private theorem seven_cross_two (hN : s.NormalizedClassTrace) (hk : opt I = 7)
    (hS : s.SevenViolationShape) {x y : Fin I.n}
    (hx : x ∈ s.sevenLaterTwoItems) (hy : y ∈ s.sevenLaterTwoItems)
    (hxy : finalDest I π x < finalDest I π y) : s.assignment (π x) ≠ s.assignment (π y) := by
  classical
  let B := finalDest I π x
  obtain ⟨hB, hTwo, P, hP, hPB⟩ := (Finset.mem_filter.mp hx).2
  have hyR := (Finset.mem_filter.mp hy).2.1
  have hn := s.regular_not_singleton hB
  let i := binOpener I π B
  let j := binSecond I π B hn
  have hpair := s.adjacentPair_of_classPairs hN.classPairs B hn
  have he : receipts I π B.val I.n = {i, j} := assembly_two_receipts hTwo hn
  have hx' : x ∈ ({i, j} : Finset (Fin I.n)) := he ▸ mem_receipts.mpr ⟨x.isLt, rfl⟩
  have hr := s.regular_pair_refusals hP hB hPB hn
  have hxR : 1 < bfLoad I π P + I.size (π x) := by
    rcases Finset.mem_insert.mp hx' with e | e
    · rw [e]; exact assembly_final hr.1
    · rw [Finset.mem_singleton.mp e]; exact assembly_final hr.2
  obtain ⟨m, hm, hms, hml⟩ := s.seven_minimum_H hS
  obtain ⟨D, hD, hd⟩ := s.seven_row_witness hS hk (s.assignment (π x))
  let d := binOpener I π D
  have hne (z : Fin I.n) (hz : finalDest I π z ∈ s.regularBins) : π z ≠ π d := by
    intro e
    have h := congrArg (finalDest I π) (π.injective e)
    rw [show finalDest I π d = D from finalDest_binOpener I π D] at h
    exact Finset.disjoint_left.mp s.seven_H_disjoint (h ▸ hz) hD
  have hyAfter : j < y := adjacent_receipts_before_later_bin I π i j y hpair.adjacent.symm
    (by simpa only [show destAt I π i = B.val from congrArg Fin.val hpair.first_dest] using he)
    (by rw [show destAt I π i = B.val from congrArg Fin.val hpair.first_dest]; exact hxy)
  have hRefY : 1 < bfLoad I π B + I.size (π y) := by
    apply noFitsAfterLast_of_laterRefusal hN.laterRefusal B j hpair.second_dest _ y hyAfter
    intro z hz
    have hz' : z ∈ ({i, j} : Finset (Fin I.n)) := he ▸
      mem_receipts.mpr ⟨z.isLt, (congrArg Fin.val hz).symm⟩
    rcases Finset.mem_insert.mp hz' with e | e
    · rw [e]; exact (binOpener_lt_binSecond I π B hn).le
    · rw [Finset.mem_singleton.mp e]
  -- Both items of B refused P and the later selected item refused B after B closed.
  -- Only the H-witness in the collision row is needed, even when it is d₀.
  intro hxyrow
  have hsub : ({π x, π y, π d} : Finset (Label I)) ⊆
      Finset.univ.filter (fun a => s.assignment a = s.assignment (π x)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hxyrow.symm, hd, d]
  have hv := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun a _ _ => (I.size_pos a).le)
  have hxyne : x ≠ y := fun e => hxy.ne (congrArg (finalDest I π) e)
  rw [Finset.sum_insert (by simp [π.injective.ne hxyne, hne x hB]), Finset.sum_pair (hne y hyR)] at hv
  have hfit := hv.trans (s.feasible (s.assignment (π x)))
  have hmd := hms (π d) (s.hBins_opener_isH hD)
  let T := (s.regularBins.erase P).erase B
  have hBe : B ∈ s.regularBins.erase P := Finset.mem_erase.mpr ⟨hPB.ne.symm, hB⟩
  have hT : T.card = 3 := by
    change ((s.regularBins.erase P).erase B).card = 3
    rw [Finset.card_erase_of_mem hBe, Finset.card_erase_of_mem hP, hS.regular]
  have hTR : T ⊆ s.regularBins := fun _ hb => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
  have hTl := s.regular_big_subset_volume hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal) T
    (hTR.trans (s.regularBins_subset_common.trans Finset.subset_union_left))
    (by rw [Finset.inter_eq_left.mpr hTR, hT])
  norm_num [hT] at hTl
  have hsum : (∑ b ∈ T, bfLoad I π b) + bfLoad I π B + bfLoad I π P =
      ∑ b ∈ s.regularBins, bfLoad I π b := by
    rw [show T = _ by rfl, Finset.sum_erase_add _ _ hBe, Finset.sum_erase_add _ _ hP]
  have hV : (∑ b ∈ s.regularBins, bfLoad I π b) + (∑ b ∈ s.hBins, bfLoad I π b) ≤ 7 := by
    rw [← Finset.sum_union s.seven_H_disjoint]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := bfLoad I π)
      (Finset.subset_univ (s.regularBins ∪ s.hBins))
      (fun b _ _ => (load_pos_of_lt I π I.n b.val b.isLt).le)
    exact h.trans ((sum_all_final_loads I π).trans_le (by simpa [hk] using volume_le_opt I))
  linarith only [hm, hmd, hml, hTl, hsum, hV, hxR, hRefY, hfit]

/-- Corrected E.4 parity injection, with no H-witness premise external to the actual classes. -/
theorem seven_later_two_injOn (hN : s.NormalizedClassTrace) (hk : opt I = 7)
    (hS : s.SevenViolationShape) : Set.InjOn (fun j => s.assignment (π j)) s.sevenLaterTwoItems := by
  classical
  intro x hx y hy he
  rcases lt_trichotomy (finalDest I π x) (finalDest I π y) with h | h | h
  · exact (s.seven_cross_two hN hk hS hx hy h he).elim
  · let B := finalDest I π x
    have ht := (Finset.mem_filter.mp hx).2.2.1
    have hn : (receipts I π B.val I.n).card ≠ 1 := by rw [ht]; decide
    have hpair := assembly_two_receipts ht hn
    have hx' : x ∈ ({binOpener I π B, binSecond I π B hn} : Finset (Fin I.n)) :=
      hpair ▸ mem_receipts.mpr ⟨x.isLt, rfl⟩
    have hy' : y ∈ ({binOpener I π B, binSecond I π B hn} : Finset (Fin I.n)) :=
      hpair ▸ mem_receipts.mpr ⟨y.isLt, congrArg Fin.val h⟩
    have hs := (hN.adjacentPair B hn).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact hx'.trans hy'.symm
    · exact (hs (by simpa only [hx', hy'] using he)).elim
    · exact (hs (by simpa only [hx', hy'] using he.symm)).elim
    · exact hx'.trans hy'.symm
  · exact (s.seven_cross_two hN hk hS hy hx h he.symm).elim

private theorem seven_pairs_card (T : Finset (Fin (bins I π)))
    (hT : ∀ b ∈ T, b ∈ s.regularBins ∧ (receipts I π b.val I.n).card = 2 ∧
      ∃ P ∈ s.regularBins, P < b) :
    ∃ A : Finset (Fin I.n), A ⊆ s.sevenLaterTwoItems ∧ A.card = 2 * T.card ∧
      ∀ x ∈ A, finalDest I π x ∈ T := by
  classical
  let f (b : Fin (bins I π)) := receipts I π b.val I.n
  refine ⟨T.biUnion f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
    have hdest : finalDest I π x = b := Fin.ext (mem_receipts.mp hxb).2.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdest.symm ▸ hT b hb⟩
  · rw [Finset.card_biUnion]
    · calc
        (∑ b ∈ T, (f b).card) = ∑ _b ∈ T, (2 : ℕ) := Finset.sum_congr rfl (fun b hb => (hT b hb).2.1)
        _ = 2 * T.card := by simp [mul_comm]
    · intro b _ c _ hbc
      exact Finset.disjoint_left.mpr fun x hx hy => hbc (Fin.ext
        ((mem_receipts.mp hx).2.trans (mem_receipts.mp hy).2.symm))
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
    have hdest : finalDest I π x = b := Fin.ext (mem_receipts.mp hxb).2.symm
    exact hdest.symm ▸ hb

private theorem seven_exists_third {C : Fin (bins I π)}
    (hn : (receipts I π C.val I.n).card ≠ 1) (h3 : 3 ≤ (receipts I π C.val I.n).card) :
    ∃ z, IsThirdReceipt C hn z ∧ binSecond I π C hn < z := by
  classical
  let i := binOpener I π C
  let j := binSecond I π C hn
  let Q := (receipts I π C.val I.n).erase i
  have hjQ : j ∈ Q := binSecond_mem_erase I π C hn
  have hQ := Finset.card_erase_add_one (binOpener_mem I π C)
  have hE := Finset.card_erase_add_one hjQ
  have hNE : (Q.erase j).Nonempty := Finset.card_pos.mp (by change Q.card + 1 = _ at hQ; omega)
  let z := (Q.erase j).min' hNE
  obtain ⟨hzj, hzQ⟩ := Finset.mem_erase.mp (Finset.min'_mem (Q.erase j) hNE)
  obtain ⟨hzi, hzR⟩ := Finset.mem_erase.mp hzQ
  have hjz : j < z := lt_of_le_of_ne (Finset.min'_le _ _ hzQ) hzj.symm
  refine ⟨z, ⟨Fin.ext (mem_receipts.mp hzR).2.symm, ?_⟩, hjz⟩
  ext x
  rw [mem_receipts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hd⟩
    by_contra! h
    have hR : x ∈ Q.erase j := Finset.mem_erase.mpr ⟨h.2,
      Finset.mem_erase.mpr ⟨h.1, mem_receipts.mpr ⟨x.isLt, hd⟩⟩⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hR)) hx
  · rintro (rfl | rfl)
    · exact ⟨(binOpener_lt_binSecond I π C hn).trans hjz, (mem_receipts.mp (binOpener_mem I π C)).2⟩
    · exact ⟨hjz, (mem_receipts.mp (Finset.mem_of_mem_erase hjQ)).2⟩

/-- The last regular bin with at least three receipts has exactly one
regular predecessor. All three later regular bins have exactly two receipts. -/
theorem seven_last_three_shape (hN : s.NormalizedClassTrace) (hk : opt I = 7)
    (hS : s.SevenViolationShape) :
    ∃ B C : Fin (bins I π), B ∈ s.regularBins ∧ C ∈ s.regularBins ∧ B < C ∧
      3 ≤ (receipts I π C.val I.n).card ∧
      (∀ P ∈ s.regularBins, P < C → P = B) ∧
      (∀ D ∈ s.regularBins, C < D → (receipts I π D.val I.n).card = 2) := by
  classical
  have hR : s.regularBins.Nonempty := Finset.card_pos.mp (by rw [hS.regular]; decide)
  let B := s.regularBins.min' hR
  have hB : B ∈ s.regularBins := Finset.min'_mem _ _
  have hmin (D : Fin (bins I π)) (hD : D ∈ s.regularBins) : B ≤ D := Finset.min'_le _ _ hD
  have hge (D : Fin (bins I π)) (hD : D ∈ s.regularBins) : 2 ≤ (receipts I π D.val I.n).card := by
    have hp := Finset.card_pos.mpr (class_receipts_nonempty I π D)
    have hn := s.regular_not_singleton hD
    omega
  let T := s.regularBins.filter fun D => B < D ∧ 3 ≤ (receipts I π D.val I.n).card
  have hT : T.Nonempty := by
    -- Otherwise the four regular bins after B contribute eight distinct rows.
    by_contra hnone
    have hE : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    let U := s.regularBins.erase B
    have hu : U.card = 4 := by rw [show U = _ by rfl, Finset.card_erase_of_mem hB, hS.regular]
    obtain ⟨A, hsub, hA, _⟩ := s.seven_pairs_card U (by
      intro D hD
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hD
      have hlt := lt_of_le_of_ne (hmin D hm) hne.symm
      have hnot : ¬ 3 ≤ (receipts I π D.val I.n).card := by
        intro hh
        have hx : D ∈ T := Finset.mem_filter.mpr ⟨hm, hlt, hh⟩
        simp [hE] at hx
      exact ⟨hm, by have := hge D hm; omega, B, hB, hlt⟩)
    have hinj : Set.InjOn (fun j => s.assignment (π j)) A :=
      fun _ hx _ hy he => s.seven_later_two_injOn hN hk hS (hsub hx) (hsub hy) he
    have hcards := Finset.card_le_card (Finset.subset_univ (A.image fun j => s.assignment (π j)))
    rw [Finset.card_image_of_injOn hinj, hA, hu, Finset.card_univ, Fintype.card_fin, hk] at hcards
    omega
  let C := T.max' hT
  obtain ⟨hC, hBC, h3⟩ := Finset.mem_filter.mp (Finset.max'_mem T hT)
  have hn := s.regular_not_singleton hC
  obtain ⟨z, hz, hjz⟩ := seven_exists_third hn h3
  have hp := s.adjacentPair_of_classPairs hN.classPairs C hn
  have hheavy (P : Fin (bins I π)) (hP : P ∈ s.regularBins) (hPC : P < C) :
      (3 / 4 : ℝ) < bfLoad I π P := by
    have hr := s.regular_pair_refusals hP hC hPC hn
    have ho : IsOpenAt I π P z := by
      have hlt := (binOpener_lt_binSecond I π C hn).trans hjz
      exact (show P.val < (stateAfter I π (binOpener I π C).val).length from
        (binOpener_opens I π C).2.symm ▸ hPC).trans_le
          (length_mono_between I π hlt.le z.isLt.le)
    have hcap := hS.pairCap P C hPC.ne
    have hrz := seven_third_receipt_refuses I π (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
      P C hPC.ne hcap _ _ z (binOpener_lt_binSecond I π C hn) hjz hp.first_dest hp.second_dest
      hz.1 ho hr.1 hr.2
    exact seven_three_refusals_force_heavy I π P C hcap _ _ z (binOpener_lt_binSecond I π C hn)
      hjz hp.first_dest hp.second_dest hz.1 hr.1 hr.2 hrz
  refine ⟨B, C, hB, hC, hBC, h3, ?_, ?_⟩
  · intro P hP hPC
    by_contra hne
    exact seven_two_heavy_predecessors_impossible I π P B (hS.pairCap P B hne)
      (hheavy P hP hPC) (hheavy B hB hBC)
  · intro D hD hCD
    by_contra hne
    have h3' : 3 ≤ (receipts I π D.val I.n).card := by have := hge D hD; omega
    have hDT : D ∈ T := Finset.mem_filter.mpr ⟨hD, hBC.trans hCD, h3'⟩
    exact (not_le_of_gt hCD) (Finset.le_max' _ _ hDT)

private theorem seven_third_data (hN : s.NormalizedClassTrace) (hS : s.SevenViolationShape)
    {B C : Fin (bins I π)} (hB : B ∈ s.regularBins) (hC : C ∈ s.regularBins) (hBC : B < C)
    (hn : (receipts I π C.val I.n).card ≠ 1) {z : Fin I.n}
    (hz : IsThirdReceipt C hn z) (hjz : binSecond I π C hn < z) :
    RefusesAt I π B (binOpener I π C) ∧ RefusesAt I π B (binSecond I π C hn) ∧
      RefusesAt I π B z ∧ I.size (π (binOpener I π C)) ≤ 1 / 2 := by
  classical
  let i := binOpener I π C
  let j := binSecond I π C hn
  have hij : i < j := binOpener_lt_binSecond I π C hn
  have hpair := s.adjacentPair_of_classPairs hN.classPairs C hn
  obtain ⟨hi, hj⟩ := s.regular_pair_refusals hB hC hBC hn
  have ho : IsOpenAt I π B z :=
    (show B.val < (stateAfter I π i.val).length from (binOpener_opens I π C).2.symm ▸ hBC).trans_le
      (length_mono_between I π (hij.trans hjz).le z.isLt.le)
  have hr := seven_third_receipt_refuses I π (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
    B C hBC.ne (hS.pairCap B C hBC.ne) i j z hij hjz hpair.first_dest hpair.second_dest hz.1 ho hi hj
  refine ⟨hi, hj, hr, ?_⟩
  have hBcap := ((s.mem_commonBins B).mp (s.regularBins_subset_common hB)).2.2
  have hjgt := assembly_final hj
  have hzgt := assembly_final hr
  have hCcap := ((s.mem_commonBins C).mp (s.regularBins_subset_common hC)).2.2
  have hsub : ({i, j, z} : Finset (Fin I.n)) ⊆ receipts I π C.val I.n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact binOpener_mem I π C
    · exact Finset.mem_of_mem_erase (binSecond_mem_erase I π C hn)
    · exact mem_receipts.mpr ⟨x.isLt, (congrArg Fin.val hz.1).symm⟩
  have hvol := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => I.size (π k)) hsub
    (fun k _ _ => (I.size_pos (π k)).le)
  rw [Finset.sum_insert (by simp [hij.ne, (hij.trans hjz).ne]), Finset.sum_pair hjz.ne,
    ← load_eq_sum_receipts I π C.val I.n le_rfl] at hvol
  change I.size (π i) + (I.size (π j) + I.size (π z)) ≤ bfLoad I π C at hvol
  linarith only [hvol, hCcap, hBcap, hjgt, hzgt]

set_option maxHeartbeats 800000 in
private theorem seven_third_no_intervening (hN : s.NormalizedClassTrace) (hS : s.SevenViolationShape)
    {B C : Fin (bins I π)} (hB : B ∈ s.regularBins) (hC : C ∈ s.regularBins) (hBC : B < C)
    (hLater : ∀ D ∈ s.regularBins, C < D → (receipts I π D.val I.n).card = 2)
    (hn : (receipts I π C.val I.n).card ≠ 1) {z : Fin I.n}
    (hz : IsThirdReceipt C hn z) (hjz : binSecond I π C hn < z) :
    (stateAfter I π z.val).length = C.val + 1 := by
  classical
  let i := binOpener I π C
  let j := binSecond I π C hn
  have hpair := s.adjacentPair_of_classPairs hN.classPairs C hn
  have hopen : C.val < (stateAfter I π z.val).length := by
    have hj := destAt_lt I π j
    rw [show destAt I π j = C.val from congrArg Fin.val hpair.second_dest] at hj
    exact hj.trans_le (length_mono_between I π (Nat.succ_le_of_lt hjz) z.isLt.le)
  by_contra hne
  have hmore : C.val + 1 < (stateAfter I π z.val).length := by omega
  let D : Fin (bins I π) := ⟨C.val + 1, hmore.trans_le (length_mono_between I π z.isLt.le le_rfl)⟩
  have hCD : C < D := Nat.lt_succ_self _
  let a := binOpener I π D
  have haz : a < z := by
    by_contra! hle
    have hlen := length_mono_between I π hle a.isLt.le
    rw [(binOpener_opens I π D).2] at hlen
    exact (not_le_of_gt hmore) hlen
  have hclass : D ∈ s.hBins ∨ D ∈ s.regularBins := by
    have hm : D ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ D
    simpa only [hS.noBig, Finset.union_empty, Finset.mem_union, ← s.regular_freaky_union,
      hS.noFreaky] using hm
  have hda : finalDest I π a = D := finalDest_binOpener I π D
  have hzd : destAt I π z = C.val := congrArg Fin.val hz.1
  rcases hclass with hH | hR
  · rcases (s.mem_hBins D).mp hH with hded | hh
    · have hs := (s.mem_dedicatedBins D).mp hded
      have hda' : destAt I π a = D.val := congrArg Fin.val hda
      have h := hN.singletonSuffix a z haz (by simpa only [hda'] using hs)
      exact hn (by simpa only [hzd] using h)
    · obtain ⟨hDn, hHuge, _⟩ := (s.mem_hugeFirstBins D).mp hh
      let b := binSecond I π D hDn
      have hp := s.adjacentPair_of_classPairs hN.classPairs D hDn
      have hja : j < a := s.second_lt_later_opener hN.classPairs hCD hn
      have h (P : Fin (bins I π)) (hPC : P ≤ C) : IsOpenAt I π P b := by
        have hlt : j < b := hja.trans (binOpener_lt_binSecond I π D hDn)
        have hj := destAt_lt I π j
        rw [show destAt I π j = C.val from congrArg Fin.val hpair.second_dest] at hj
        change P.val < (stateAfter I π b.val).length
        exact (show P.val ≤ C.val from hPC).trans_lt
          (hj.trans_le (length_mono_between I π (show j.val + 1 ≤ b.val from Nat.succ_le_of_lt hlt) b.isLt.le))
      obtain ⟨hi, hj⟩ := s.regular_pair_refusals hB hC hBC hn
      by_cases hheavy : 2 / 3 ≤ load (stateAfter I π b.val) B.val
      · exact seven_no_light_huge_first_pair I π D B (hS.pairCap D B (hBC.trans hCD).ne.symm)
          a b (binOpener_lt_binSecond I π D hDn) hda hp.second_dest hHuge (hS.light D hH) (h B hBC.le) hheavy
      · have hmi := assembly_mono B ((binOpener_lt_binSecond I π C hn).trans hja).le a.isLt.le
        have hmj := assembly_mono B hja.le a.isLt.le
        have hma := assembly_mono B (binOpener_lt_binSecond I π D hDn).le b.isLt.le
        have hmem (k : Fin I.n) (hk : k < b) (hd : finalDest I π k = C) :
            k ∈ receipts I π C.val b.val := mem_receipts.mpr ⟨hk, (congrArg Fin.val hd).symm⟩
        have hsub : ({i, j} : Finset (Fin I.n)) ⊆ receipts I π C.val b.val :=
          Finset.insert_subset_iff.mpr ⟨hmem i ((binOpener_lt_binSecond I π C hn).trans
            (hja.trans (binOpener_lt_binSecond I π D hDn))) hpair.first_dest,
            Finset.singleton_subset_iff.mpr (hmem j (hja.trans (binOpener_lt_binSecond I π D hDn)) hpair.second_dest)⟩
        have hvol := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => I.size (π k)) hsub
          (fun k _ _ => (I.size_pos (π k)).le)
        rw [Finset.sum_pair (binOpener_lt_binSecond I π C hn).ne,
          ← load_eq_sum_receipts I π C.val b.val b.isLt.le] at hvol
        change 1 < load (stateAfter I π i.val) B.val + I.size (π i) at hi
        change 1 < load (stateAfter I π j.val) B.val + I.size (π j) at hj
        have hCHeavy : 2 / 3 ≤ load (stateAfter I π b.val) C.val := by
          linarith only [hi, hj, hmi, hmj, hma, hheavy, hvol]
        exact seven_no_light_huge_first_pair I π D C (hS.pairCap D C hCD.ne.symm)
          a b (binOpener_lt_binSecond I π D hDn) hda hp.second_dest hHuge (hS.light D hH) (h C le_rfl) hCHeavy
  · have ht := hLater D hR hCD
    have hDn := s.regular_not_singleton hR
    let b := binSecond I π D hDn
    have hp := s.adjacentPair_of_classPairs hN.classPairs D hDn
    have hbz : b < z := by
      have hle : b ≤ z := by change b.val ≤ z.val; have := hp.adjacent; change a.val < z.val at haz; omega
      exact lt_of_le_of_ne hle (fun e => hCD.ne (hz.1.symm.trans ((congrArg (finalDest I π) e).symm.trans hp.second_dest)))
    obtain ⟨ha, hb⟩ := s.regular_pair_refusals hC hR hCD hDn
    exact seven_no_interposed_regular_pair I π (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
      C D (hS.pairCap C D hCD.ne) a b z hp.adjacent.symm hbz hda hp.second_dest hz.1
      (assembly_two_receipts ht hDn) hCD.ne ha hb

/-- The first two regular bins in the last-three shape are the first two
actual BF bins, including the case with a small dedicated singleton. -/
theorem seven_first_two_actual (hN : s.NormalizedClassTrace) (hk : opt I = 7)
    (hS : s.SevenViolationShape) {B C : Fin (bins I π)} (hB : B ∈ s.regularBins)
    (hC : C ∈ s.regularBins) (hBC : B < C) (h3 : 3 ≤ (receipts I π C.val I.n).card)
    (hFirst : ∀ P ∈ s.regularBins, P < C → P = B) : B.val = 0 ∧ C.val = 1 := by
  classical
  have hn := s.regular_not_singleton hC
  obtain ⟨z, hz, hjz⟩ := seven_exists_third hn h3
  obtain ⟨_, _, _, hnh⟩ := s.seven_third_data hN hS hB hC hBC hn hz hjz
  have hunique (D : Fin (bins I π)) (hDC : D < C) : D = B := by
    have hm : D ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ D
    have hclass : D ∈ s.hBins ∨ D ∈ s.regularBins := by
      simpa only [hS.noBig, Finset.union_empty, Finset.mem_union, ← s.regular_freaky_union,
        hS.noFreaky] using hm
    rcases hclass with hD | hD
    · exfalso
      rcases (s.mem_hBins D).mp hD with hded | _
      · have hd := (s.mem_dedicatedBins D).mp hded
        have hbefore := binOpener_strictMono I π hDC
        apply hn
        have hdd : destAt I π (binOpener I π D) = D.val := congrArg Fin.val (finalDest_binOpener I π D)
        have hcd : destAt I π (binOpener I π C) = C.val := congrArg Fin.val (finalDest_binOpener I π C)
        have h := hN.singletonSuffix _ _ hbefore (by simpa only [hdd] using hd)
        simpa only [hcd] using h
      · obtain ⟨hi, hj⟩ := binOpeningPair_refused I π C D hn hDC hnh
        have hr₁ := assembly_final hi
        have hr₂ := assembly_final hj
        let i := binOpener I π C
        let j := binSecond I π C hn
        have hsub : ({i, j} : Finset (Fin I.n)) ⊆ receipts I π C.val I.n :=
          Finset.insert_subset_iff.mpr ⟨binOpener_mem I π C,
            Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (binSecond_mem_erase I π C hn))⟩
        have hCL := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => I.size (π k)) hsub
          (fun k _ _ => (I.size_pos (π k)).le)
        rw [Finset.sum_pair (binOpener_lt_binSecond I π C hn).ne,
          ← load_eq_sum_receipts I π C.val I.n le_rfl] at hCL
        change I.size (π i) + I.size (π j) ≤ bfLoad I π C at hCL
        have hdl := hS.light D hD
        have hDCload : (4 / 3 : ℝ) < bfLoad I π D + bfLoad I π C := by
          linarith only [hr₁, hr₂, hCL, hdl]
        let R' := s.regularBins.erase C
        let H' := s.hBins.erase D
        have hR' : R'.card = 4 := by rw [show R' = _ by rfl, Finset.card_erase_of_mem hC, hS.regular]
        have hH' : H'.card = 6 := by rw [show H' = _ by rfl, Finset.card_erase_of_mem hD, hS.charged]
        have hRsub : R' ⊆ s.regularBins := Finset.erase_subset _ _
        have hRL := s.regular_big_subset_volume hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
          R' (hRsub.trans (s.regularBins_subset_common.trans Finset.subset_union_left))
          (by rw [Finset.inter_eq_left.mpr hRsub, hR']; decide)
        have hHL := sum_actual_load_gt_half_card I π H' (by rw [hH']; decide)
        change (H'.card : ℝ) / 2 < ∑ b ∈ H', bfLoad I π b at hHL
        norm_num [hR'] at hRL
        norm_num [hH'] at hHL
        have hr := Finset.sum_erase_add s.regularBins (bfLoad I π) hC
        have hh := Finset.sum_erase_add s.hBins (bfLoad I π) hD
        have hV : (∑ b ∈ s.regularBins, bfLoad I π b) + (∑ b ∈ s.hBins, bfLoad I π b) ≤ 7 := by
          rw [← Finset.sum_union s.seven_H_disjoint]
          have h := Finset.sum_le_sum_of_subset_of_nonneg (f := bfLoad I π)
            (Finset.subset_univ (s.regularBins ∪ s.hBins))
            (fun b _ _ => (load_pos_of_lt I π I.n b.val b.isLt).le)
          exact h.trans ((sum_all_final_loads I π).trans_le (by simpa [hk] using volume_le_opt I))
        change (∑ b ∈ R', bfLoad I π b) + bfLoad I π C = _ at hr
        change (∑ b ∈ H', bfLoad I π b) + bfLoad I π D = _ at hh
        linarith only [hDCload, hRL, hHL, hr, hh, hV]
    · exact hFirst D hD hDC
  have hb : B.val = 0 := by
    let zero : Fin (bins I π) := ⟨0, by rw [hS.count]; decide⟩
    have hzlt : zero < C := by change 0 < C.val; exact Nat.zero_lt_of_lt hBC
    exact (congrArg Fin.val (hunique zero hzlt)).symm
  refine ⟨hb, ?_⟩
  have hle : 1 ≤ C.val := by change B.val < C.val at hBC; omega
  by_contra hne
  let one : Fin (bins I π) := ⟨1, by rw [hS.count]; decide⟩
  have ho : one < C := by change 1 < C.val; omega
  have he : 1 = B.val := congrArg Fin.val (hunique one ho)
  omega

set_option maxHeartbeats 1000000 in
/-- Appendix E.4: on an actual normalized trace and the selected optimum,
Best Fit cannot use twelve or more bins when OPT is seven. -/
theorem seven_no_violation (hN : s.NormalizedClassTrace) (hk : opt I = 7) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  by_contra hbad
  have hS := s.seven_violation_shape hN hk hbad
  obtain ⟨B, C, hB, hC, hBC, h3, hFirst, hLater⟩ := s.seven_last_three_shape hN hk hS
  have hn := s.regular_not_singleton hC
  obtain ⟨z, hz, hjz⟩ := seven_exists_third hn h3
  let i := binOpener I π C
  let j := binSecond I π C hn
  have hpair := s.adjacentPair_of_classPairs hN.classPairs C hn
  obtain ⟨hri, hrj, hrz, hnh⟩ := s.seven_third_data hN hS hB hC hBC hn hz hjz
  have hlen := s.seven_third_no_intervening hN hS hB hC hBC hLater hn hz hjz
  obtain ⟨_, hijRow, hizRow, hjzRow⟩ := hN.adjacentTriple C hn z hz hnh hlen
  let U : Finset (Fin I.n) := {i, j, z}
  let f (a : Fin I.n) := s.assignment (π a)
  have hU : U.card = 3 := by simp [U, i, j, (binOpener_lt_binSecond I π C hn).ne,
    (binOpener_lt_binSecond I π C hn |>.trans hjz).ne, hjz.ne]
  have hUi : Set.InjOn f U := by
    intro x hx y hy h
    change x ∈ ({i, j, z} : Finset (Fin I.n)) at hx
    change y ∈ ({i, j, z} : Finset (Fin I.n)) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | rfl | exact (hijRow h).elim | exact (hijRow h.symm).elim |
      exact (hizRow h).elim | exact (hizRow h.symm).elim | exact (hjzRow h).elim | exact (hjzRow h.symm).elim
  let T := (s.regularBins.erase C).erase B
  have hBe : B ∈ s.regularBins.erase C := Finset.mem_erase.mpr ⟨hBC.ne, hB⟩
  have hT : T.card = 3 := by
    rw [show T = _ by rfl, Finset.card_erase_of_mem hBe, Finset.card_erase_of_mem hC, hS.regular]
  have hTlt (D : Fin (bins I π)) (hD : D ∈ T) : C < D := by
    obtain ⟨hneB, hD⟩ := Finset.mem_erase.mp hD
    obtain ⟨hneC, hD⟩ := Finset.mem_erase.mp hD
    exact lt_of_not_ge fun h => hneB (hFirst D hD (lt_of_le_of_ne h hneC))
  have hTR (D : Fin (bins I π)) (hD : D ∈ T) : D ∈ s.regularBins :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD)
  obtain ⟨A, hA, hcardA, hDestA⟩ := s.seven_pairs_card T (fun D hD =>
    ⟨hTR D hD, hLater D (hTR D hD) (hTlt D hD), C, hC, hTlt D hD⟩)
  have hAi : Set.InjOn f A := fun _ hx _ hy he => s.seven_later_two_injOn hN hk hS (hA hx) (hA hy) he
  let bad : Finset (Fin (opt I)) := s.d0.elim ∅ fun a => {s.assignment a}
  have hBad : bad.card ≤ 1 := by cases e : s.d0 <;> simp [bad, e]
  have hbadMem (a : Label I) (ha : s.d0 = some a) : s.assignment a ∈ bad := by simp [bad, ha]
  -- At most one row misses the later pairs, and at most one is the d₀ row.
  obtain ⟨r, hrU, hrA, hrbad⟩ : ∃ r ∈ U.image f, r ∈ A.image f ∧ r ∉ bad := by
    by_contra! hnone
    let missing := Finset.univ \ A.image f
    have hcover : U.image f ⊆ missing ∪ bad := by
      intro r hr
      by_cases ha : r ∈ A.image f
      · exact Finset.mem_union_right _ (hnone r hr ha)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)
    have hbound := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A.image f))
    change missing.card + (A.image f).card = _ at hs
    rw [Finset.card_image_of_injOn hAi, hcardA, hT, Finset.card_univ, Fintype.card_fin] at hs
    rw [Finset.card_image_of_injOn hUi, hU] at hbound
    omega
  obtain ⟨c₀, hc₀, hrow₀⟩ := Finset.mem_image.mp hrU
  obtain ⟨c, hc, hrow⟩ := Finset.mem_image.mp hrA
  obtain ⟨D, hD, hdRow⟩ := s.seven_row_witness hS hk r
  let d := binOpener I π D
  have hdDest : finalDest I π d = D := finalDest_binOpener I π D
  have hcR := hTR _ (hDestA c hc)
  have hcLt := hTlt _ (hDestA c hc)
  have h₀Dest : finalDest I π c₀ = C := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hc₀
    rcases hc₀ with rfl | rfl | rfl
    · exact hpair.first_dest
    · exact hpair.second_dest
    · exact hz.1
  have hRef₀ : 1 < bfLoad I π B + I.size (π c₀) := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hc₀
    rcases hc₀ with rfl | rfl | rfl
    · exact assembly_final hri
    · exact assembly_final hrj
    · exact assembly_final hrz
  have hRef : 1 < bfLoad I π C + I.size (π c) := by
    let E := finalDest I π c
    have ht := hLater E hcR hcLt
    have he := s.regular_not_singleton hcR
    have hm : c ∈ receipts I π E.val I.n := mem_receipts.mpr ⟨c.isLt, rfl⟩
    rw [assembly_two_receipts ht he, Finset.mem_insert, Finset.mem_singleton] at hm
    obtain ⟨h₁, h₂⟩ := s.regular_pair_refusals hC hcR hcLt he
    rcases hm with hm | hm
    · rw [hm]; exact assembly_final h₁
    · rw [hm]; exact assembly_final h₂
  have hdHuge : 1 / 2 < I.size (π d) := by
    rcases s.hBins_opener_isH hD with hd | ⟨hd, _⟩
    · exact (hrbad (hdRow ▸ hbadMem (π d) hd)).elim
    · exact hd
  have hneD (x : Fin I.n) (hx : finalDest I π x ∈ s.regularBins) : x ≠ d := by
    intro e
    rw [e, hdDest] at hx
    exact Finset.disjoint_left.mp s.seven_H_disjoint hx hD
  exact seven_last_cross_pair_impossible I π s.assignment s.feasible B C (hS.pairCap B C hBC.ne)
    c₀ c d (fun e => hcLt.ne (h₀Dest.symm.trans (congrArg (finalDest I π) e)))
    (hneD c₀ (h₀Dest.symm ▸ hC)) (hneD c hcR) (hrow.trans hrow₀.symm) (hdRow.trans hrow₀.symm)
    hdHuge hRef₀ hRef

end BFAbsolute.DosaSgall.ClassSelection
