import BFAbsolute.Head.DosaSgallFreakyParityVolume
import BFAbsolute.Head.DosaSgallStructureFreakyResidue
import BFAbsolute.Head.DosaSgallSevenParity

/-! Actual residue Case 3, keeping the freaky competitor and its offline row. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem fp_bad (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) :
    ¬ bins I π ≤ (17 * opt I) / 10 := by
  intro h
  have hn : 10 * bins I π ≤ 17 * opt I := by omega
  have hr : 10 * (bins I π : ℝ) ≤ 17 * (opt I : ℝ) := by exact_mod_cast hn
  linarith

private theorem fp_volume_split :
    (∑ b ∈ s.bigBins, bfLoad I π b) + (∑ b ∈ s.hBins, bfLoad I π b) +
      (∑ b ∈ s.commonBins, bfLoad I π b) = volume I := by
  rw [add_comm (∑ b ∈ s.bigBins, bfLoad I π b), ← Finset.sum_union s.hBins_big_disjoint,
    ← Finset.sum_union s.hBins_big_common_disjoint, s.classBins_union]
  exact sum_all_final_loads I π

private theorem fp_big_load : (5 / 6 : ℝ) * s.bigBins.card ≤ ∑ b ∈ s.bigBins, bfLoad I π b := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
    (Finset.sum_le_sum (s := s.bigBins) (fun b hb => ((s.mem_bigBins b).mp hb).2.2))

/-- At a saturated seven-residue, even the crude actual common/big volume
bound forces the small singleton to exceed 7/15. -/
theorem freaky_parity_delta_lt_thirtieth (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    (hH : s.hBins.card = opt I) {z : Label I} (hz : s.d0 = some z) :
    (1 / 2 : ℝ) - I.size z < 1 / 30 := by
  have hr := s.regular_count_actual hN (by omega) (fp_bad hres) 1 le_rfl (by linarith)
  have hcr := Finset.card_le_card s.regularBins_subset_common
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  have hrn : (9 : ℝ) < s.regularBins.card := by linarith only [hkR, hr]
  have hrc : 9 < s.regularBins.card := by exact_mod_cast hrn
  have h3 : 3 ≤ s.commonBins.card := by omega
  have hc := s.common_big_subset_volume hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
    s.commonBins Finset.subset_union_left (by simpa using h3)
  have hh := s.hBins_load_of_d0 hz
  rw [hH] at hh
  have hcount := s.classBins_card
  rw [hH] at hcount
  have hcountR : (opt I : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by exact_mod_cast hcount
  by_contra! hn
  have hmul := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ (opt I : ℝ) - 2 by linarith)
  have hbig : (0 : ℝ) ≤ s.bigBins.card := Nat.cast_nonneg _
  linarith only [s.fp_volume_split, volume_le_opt I, hres, s.fp_big_load, hc, hh, hcountR, hmul, hbig]

private theorem fp_row_three {a b d : Label I} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hb : s.assignment b = s.assignment a) (hd : s.assignment d = s.assignment a) :
    I.size a + I.size b + I.size d ≤ 1 := by
  classical
  have hsub : ({a, b, d} : Finset (Label I)) ⊆ Finset.univ.filter (fun x => s.assignment x = s.assignment a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hb, hd]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub (fun x _ _ => (I.size_pos x).le)
  rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at hs
  simpa only [add_assoc] using hs.trans (s.feasible (s.assignment a))

private theorem fp_pair_of_rank {P B : Fin (bins I π)} {u v : Fin I.n}
    (h : D1Edge I π P B u v) (hTwo : (receipts I π B.val I.n).card = 2) :
    receipts I π B.val I.n = {u, v} := by
  classical
  obtain ⟨hu, hv⟩ := d1_opening_nonsmall h
  have huv : u ≠ v := by
    intro e
    have hh := h.pair.adjacent
    rw [e] at hh
    omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hu).1,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hv).1⟩
  · rw [Finset.card_pair huv, hTwo]

private theorem fp_no_f1_after {F B : Fin (bins I π)} (hf : s.specialBin = some F) (hFB : F < B)
    {j : Fin I.n} (hj : j ∈ receipts I π B.val I.n) : s.f1 ≠ some (π j) := by
  intro h
  have he := Option.some.inj (((s.specialBin_eq_some_iff F).mp hf).symm.trans h)
  have hjd : finalDest I π j = B := Fin.ext (mem_receipts.mp hj).2.symm
  exact hFB.ne (by simpa only [finalDest_binOpener, hjd] using congrArg (finalDest I π) (π.injective he))

private theorem fp_nothuge (hH : s.hBins.card = opt I) {F B : Fin (bins I π)}
    (hf : s.specialBin = some F) (hFB : F < B) (hB : B ∈ s.commonBins) {j : Fin I.n}
    (hj : j ∈ receipts I π B.val I.n) : I.size (π j) ≤ 1 / 2 := by
  by_contra! h
  have hDest : finalDest I π j = B := Fin.ext (mem_receipts.mp hj).2.symm
  have hnon : finalDest I π j ∉ s.hBins := by
    rw [hDest]
    exact fun hh => Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hh) hB
  exact s.receipt_not_H_of_saturated hH j hnon (Or.inr ⟨h, s.fp_no_f1_after hf hFB hj⟩)

private theorem fp_avoids_small_row (hH : s.hBins.card = opt I) {F B : Fin (bins I π)}
    (hf : s.specialBin = some F) (hFB : F < B) (hB : B ∈ s.commonBins) {z : Label I} (hz : s.d0 = some z) (hΔ : (1 / 2 : ℝ) - I.size z < 1 / 30)
    {j : Fin I.n} (hj : j ∈ d1Medium I π B) : s.assignment (π j) ≠ s.assignment z := by
  intro hrow
  let f := π (binOpener I π F)
  have hf₁ : s.f1 = some f := (s.specialBin_eq_some_iff F).mp hf
  obtain ⟨z', hz', hfrow⟩ := s.row_of_f1 f hf₁
  have he : z' = z := Option.some.inj (hz'.symm.trans hz)
  rw [he] at hfrow
  have hh := s.f1_huge f hf₁
  have hm := (Finset.mem_filter.mp hj).2
  have hzS := s.d0_small z hz
  have hn₁ : π j ≠ z := by
    intro e
    have hdest : finalDest I π j = B := Fin.ext (mem_receipts.mp (Finset.mem_filter.mp hj).1).2.symm
    have hn : finalDest I π j ∉ s.hBins := by
      rw [hdest]
      exact fun h => Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ h) hB
    exact s.receipt_not_H_of_saturated hH j hn (Or.inl (e.symm ▸ hz))
  have hn₂ : π j ≠ f := fun e => s.fp_no_f1_after hf hFB (Finset.mem_filter.mp hj).1 (e.symm ▸ hf₁)
  have hn₃ : z ≠ f := by intro e; rw [e] at hzS; linarith
  have hcap := s.fp_row_three hn₁ hn₂ hn₃ hrow.symm (hfrow.symm.trans hrow.symm)
  linarith only [hcap, hm, hh, hΔ]

private theorem fp_receipt_dest {B : Fin (bins I π)} {j : Fin I.n} (hj : j ∈ receipts I π B.val I.n) :
    finalDest I π j = B := Fin.ext (mem_receipts.mp hj).2.symm

private theorem fp_cross (hN : s.NormalizedClassTrace) (hH : s.hBins.card = opt I)
    {F G B C : Fin (bins I π)} (hFG : s.FreakyCompetitor F G) (hFB : F < B) (hBC : B < C)
    (hB : B ∈ s.regularBins) (hC : C ∈ s.regularBins)
    {z : Label I} (hz : s.d0 = some z) (hΔ : (1 / 2 : ℝ) - I.size z < 1 / 30)
    (hTwo : (receipts I π B.val I.n).card = 2) {a c : Fin I.n}
    (ha : a ∈ receipts I π B.val I.n) (hc : c ∈ d1Medium I π C) :
    s.assignment (π a) ≠ s.assignment (π c) := by
  classical
  intro hrow
  let hBc := s.regularBins_subset_common hB
  let hCc := s.regularBins_subset_common hC
  obtain ⟨u, v, h⟩ := s.d1Edge_of_common_regular hN.classPairs hFG.2.2.1 hB (hFG.2.2.2.1.trans hFB)
  have he := fp_pair_of_rank h hTwo
  obtain ⟨hu, hv⟩ := d1_opening_nonsmall h
  have haM : a ∈ d1Medium I π B := by
    rw [he, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hac : a ≠ c := fun e => hBC.ne ((fp_receipt_dest ha).symm.trans (e ▸ fp_receipt_dest (Finset.mem_filter.mp hc).1))
  obtain ⟨⟨D, hD⟩, hdrow⟩ := s.h_opener_row_surjective hH (s.assignment (π a))
  let d := π (binOpener I π D)
  have hd := s.hBins_opener_isH hD
  have hnh {E : Fin (bins I π)} (hE : E ∈ s.commonBins) {t : Fin I.n}
      (ht : t ∈ receipts I π E.val I.n) : π t ≠ d := by
    intro e
    have hD' : finalDest I π t ∈ s.hBins := by
      rw [π.injective e, finalDest_binOpener]
      exact hD
    rw [fp_receipt_dest ht] at hD'
    exact Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hD') hE
  have hcap := s.fp_row_three (π.injective.ne hac) (hnh hBc ha)
    (hnh hCc (Finset.mem_filter.mp hc).1) hrow.symm hdrow
  rcases hd with hd | ⟨hd, _⟩
  · have hdz : d = z := Option.some.inj (hd.symm.trans hz)
    exact s.fp_avoids_small_row hH hFG.1 hFB hBc hz hΔ haM (hdrow.symm.trans (congrArg s.assignment hdz))
  · obtain ⟨p, q, hEdge⟩ := s.d1Edge_of_common_regular hN.classPairs hBc hC hBC
    have hr := (d1_medium_refusal hEdge hc).2
    have huv : u ≠ v := by intro e; have hh := h.pair.adjacent; rw [e] at hh; omega
    have hload : bfLoad I π B = I.size (π u) + I.size (π v) := by
      rw [bfLoad, load_eq_sum_receipts I π _ _ le_rfl, he, Finset.sum_pair huv]
    have hNu := s.fp_nothuge hH hFG.1 hFB hBc (Finset.mem_filter.mp hu).1
    have hNv := s.fp_nothuge hH hFG.1 hFB hBc (Finset.mem_filter.mp hv).1
    rw [he, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> linarith only [hd, hcap, hr, hload, hNu, hNv]

/-- Once successors have exactly two actual receipts, the restricted
injection also excludes an earliest collision in the second regular bin.
The `d₀` witness shares its row with the freaky opener, which leaves no
room even for one selected non-small receipt. -/
theorem freaky_parity_injective_actual_two (hN : s.NormalizedClassTrace)
    (hk : 17 ≤ opt I) (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    (hH : s.hBins.card = opt I) {F G : Fin (bins I π)} (hFG : s.FreakyCompetitor F G)
    (hEarly : ∀ B ∈ s.regularBins.erase G, F < B)
    (hTwo : ∀ B ∈ s.regularBins.erase G, (receipts I π B.val I.n).card = 2) :
    Set.InjOn (fun j => s.assignment (π j))
      ((s.regularBins.erase G).biUnion fun B => receipts I π B.val I.n) := by
  classical
  obtain ⟨_, j₀, _, hz, _⟩ := s.freakyCompetitor_witness hN.classPairs hN.laterRefusal hFG
  have hΔ := s.freaky_parity_delta_lt_thirtieth hN hk hres hH hz
  have hpair {B : Fin (bins I π)} (hB : B ∈ s.regularBins.erase G) :
      ∃ h : (receipts I π B.val I.n).card ≠ 1,
        receipts I π B.val I.n = {binOpener I π B, binSecond I π B h} ∧
        d1Medium I π B = receipts I π B.val I.n := by
    have hBc := s.regularBins_subset_common (Finset.mem_of_mem_erase hB)
    have h := ((s.mem_commonBins B).mp hBc).1
    have hGB := hFG.2.2.2.1.trans (hEarly B hB)
    have hp := s.adjacentPair_of_classPairs hN.classPairs B h
    have hG : IsOpenAt I π G (binOpener I π B) := by
      unfold IsOpenAt; rwa [(binOpener_opens I π B).2]
    let edge : D1Edge I π G B (binOpener I π B) (binSecond I π B h) :=
      ⟨hp, hG, s.regular_opening_refusal_branch hFG.2.2.1 (Finset.mem_of_mem_erase hB) hGB h,
        ((s.mem_commonBins G).mp hFG.2.2.1).2.2, ((s.mem_commonBins B).mp hBc).2.2⟩
    have he := fp_pair_of_rank edge (hTwo B hB)
    obtain ⟨h₁, h₂⟩ := d1_opening_nonsmall edge
    refine ⟨h, he, Finset.Subset.antisymm (Finset.filter_subset _ _) ?_⟩
    rw [he]
    exact Finset.insert_subset_iff.mpr ⟨h₁, Finset.singleton_subset_iff.mpr h₂⟩
  intro a ha c hc hr
  obtain ⟨B, hB, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨C, hC, hc⟩ := Finset.mem_biUnion.mp hc
  rcases lt_trichotomy B C with h | e | h
  · have hcm := (hpair hC).choose_spec.2.symm ▸ hc
    exact (s.fp_cross hN hH hFG (hEarly B hB) h (Finset.mem_of_mem_erase hB)
      (Finset.mem_of_mem_erase hC) hz hΔ (hTwo B hB) ha hcm hr).elim
  · subst C
    obtain ⟨hn, he, _⟩ := hpair hB
    have hs := (hN.adjacentPair B hn).2
    rw [he, Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · rfl
    · exact (hs hr).elim
    · exact (hs hr.symm).elim
    · rfl
  · have ham := (hpair hB).choose_spec.2.symm ▸ ha
    exact (s.fp_cross hN hH hFG (hEarly C hC) h (Finset.mem_of_mem_erase hC)
      (Finset.mem_of_mem_erase hB) hz hΔ (hTwo C hC) hc ham hr.symm).elim

/-- Actual Case 3 volume contradiction when each later rank-two bin has
exactly two receipts. No separate parity or no-collision premise appears. -/
theorem freaky_parity_cap_actual_two (hN : s.NormalizedClassTrace)
    (hk : 17 ≤ opt I) (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    (hH : s.hBins.card = opt I) {F G : Fin (bins I π)} (hFG : s.FreakyCompetitor F G)
    (hEarly : ∀ B ∈ s.regularBins.erase G, F < B)
    (hTwo : ∀ B ∈ s.regularBins.erase G, (receipts I π B.val I.n).card = 2) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  exfalso
  have hF := (s.mem_freakyBins F).mpr ⟨G, hFG⟩
  have hG := s.competitor_regular hFG
  have hFc := hFG.2.1
  have hGc := hFG.2.2.1
  let U := s.regularBins.erase G
  let A := U.biUnion fun B => receipts I π B.val I.n
  let f (j : Fin I.n) := s.assignment (π j)
  have hAi : Set.InjOn f A := s.freaky_parity_injective_actual_two hN hk hres hH hFG hEarly hTwo
  have hA : A.card = 2 * U.card := by
    rw [show A = _ by rfl, Finset.card_biUnion]
    · calc
        (∑ B ∈ U, (receipts I π B.val I.n).card) = ∑ _B ∈ U, (2 : ℕ) := Finset.sum_congr rfl hTwo
        _ = 2 * U.card := by simp [mul_comm]
    · intro B _ C _ hne
      exact Finset.disjoint_left.mpr fun j hj hk => hne ((fp_receipt_dest hj).symm.trans (fp_receipt_dest hk))
  have hcard := Finset.card_le_card (Finset.subset_univ (A.image f))
  rw [Finset.card_image_of_injOn hAi, hA, Finset.card_univ, Fintype.card_fin] at hcard
  have hU : U.card + 1 = s.regularBins.card := Finset.card_erase_add_one hG
  have hcR := s.regular_freaky_card
  rw [s.freakyBins_eq_singleton hF, Finset.card_singleton] at hcR
  -- Use the odd seven-residue parity. It follows from the integer BF count.
  have hresN : 10 * bins I π = 17 * opt I + 1 := by
    have h : 10 * (bins I π : ℝ) = 17 * (opt I : ℝ) + 1 := by linarith
    exact_mod_cast h
  have hodd : opt I % 2 = 1 := by omega
  have hγN : 2 * s.commonBins.card ≤ opt I + 3 := by omega
  have hγR : (2 : ℝ) * s.commonBins.card ≤ (opt I : ℝ) + 3 := by exact_mod_cast hγN
  have hρ := s.regular_count_actual hN (by omega) (fp_bad hres) 1 le_rfl (by linarith)
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  have hρR : (9 : ℝ) < s.regularBins.card := by linarith only [hρ, hkR]
  have hρN : 9 < s.regularBins.card := by exact_mod_cast hρR
  let T := (s.commonBins.erase F).erase G
  have hGe : G ∈ s.commonBins.erase F := Finset.mem_erase.mpr ⟨hFG.2.2.2.1.ne, hGc⟩
  have hT : T.card + 2 = s.commonBins.card := by
    have hh := Finset.card_erase_add_one hGe
    have hj := Finset.card_erase_add_one hFc
    change T.card + 1 = _ at hh
    omega
  have hTc : T ⊆ s.commonBins := fun _ hb => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
  have hTload := s.common_big_subset_volume hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
    T (hTc.trans Finset.subset_union_left) (by rw [Finset.inter_eq_left.mpr hTc]; omega)
  have hTR : (T.card : ℝ) + 2 = s.commonBins.card := by exact_mod_cast hT
  have hsum : (∑ b ∈ T, bfLoad I π b) + bfLoad I π G + bfLoad I π F = ∑ b ∈ s.commonBins, bfLoad I π b := by
    rw [show T = _ by rfl, Finset.sum_erase_add _ _ hGe, Finset.sum_erase_add _ _ hFc]
  obtain ⟨_, j₀, _, hz, _, _, _, _, hp⟩ := s.freakyCompetitor_witness hN.classPairs hN.laterRefusal hFG
  let Δ := (1 / 2 : ℝ) - I.size (π j₀)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (s.d0_small _ hz)
  have hHL := s.hBins_load_of_d0 hz
  rw [hH] at hHL
  have hcount := s.classBins_card
  rw [hH] at hcount
  apply freaky_before_two_volume (bins I π) (opt I) s.commonBins.card s.bigBins.card Δ
    (∑ b ∈ s.bigBins, bfLoad I π b) (∑ b ∈ s.hBins, bfLoad I π b) (bfLoad I π F + bfLoad I π G)
    (∑ b ∈ T, bfLoad I π b) (volume I) (by omega) hΔ (by omega) hres (by linarith only [hγR])
    s.fp_big_load hHL (by dsimp only [Δ]; linarith only [hp]) (by linarith only [hTload, hTR])
    (by linarith only [s.fp_volume_split, hsum]) (volume_le_opt I)

private theorem fp_medium_pair {B : Fin (bins I π)} {u v : Fin I.n} {P : Fin (bins I π)}
    (h : D1Edge I π P B u v) (hRank : (d1Medium I π B).card = 2) :
    d1Medium I π B = {u, v} := by
  classical
  obtain ⟨hu, hv⟩ := d1_opening_nonsmall h
  have huv : u ≠ v := by
    intro e
    have ha := h.pair.adjacent
    rw [e] at ha
    omega
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hu,
    Finset.singleton_subset_iff.mpr hv⟩) (by rw [Finset.card_pair huv, hRank])

private theorem fp_all_nonsmall_after_rank_two (hN : s.NormalizedClassTrace)
    {G A B : Fin (bins I π)} (hG : G ∈ s.commonBins) (hA : A ∈ s.regularBins)
    (hB : B ∈ s.regularBins) (hGA : G < A) (hAB : A < B) (hRank : (d1Medium I π A).card = 2)
    {j : Fin I.n} (hj : j ∈ receipts I π B.val I.n) : 1 / 6 < I.size (π j) := by
  have hAc := s.regularBins_subset_common hA
  have hBc := s.regularBins_subset_common hB
  by_contra! hsmall
  have hAopen : IsOpenAt I π A j := by
    unfold IsOpenAt
    have hm := length_mono_between I π (binOpener_le I π B hj) j.isLt.le
    rw [(binOpener_opens I π B).2] at hm
    exact (show A.val < B.val from hAB).trans_le hm
  obtain ⟨k, hjk, hk, hsize⟩ := later_nonsmall_of_small_common
    (noFitsAfterLast_of_laterRefusal hN.laterRefusal) hAopen hAB.ne (fp_receipt_dest hj)
    ((s.mem_commonBins A).mp hAc).2.2 ((s.mem_commonBins B).mp hBc).2.2 hsmall
  have hlt := (binOpener_le I π B hj).trans_lt hjk
  have hn := ((s.mem_commonBins A).mp hAc).1
  have hp := s.adjacentPair_of_classPairs hN.classPairs A hn
  have hO : IsOpenAt I π G (binOpener I π A) := by
    unfold IsOpenAt; rwa [(binOpener_opens I π A).2]
  let h : D1Edge I π G A (binOpener I π A) (binSecond I π A hn) :=
    ⟨hp, hO, s.regular_opening_refusal_branch hG hA hGA hn,
      ((s.mem_commonBins G).mp hG).2.2, ((s.mem_commonBins A).mp hAc).2.2⟩
  have hlt' := (s.second_lt_later_opener hN.classPairs hAB hn).trans hlt
  have hmem : k ∈ d1Medium I π A := Finset.mem_filter.mpr
    ⟨mem_receipts.mpr ⟨k.isLt, (congrArg Fin.val hk).symm⟩, hsize⟩
  rw [fp_medium_pair h hRank, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact (not_lt_of_ge (binOpener_lt_binSecond I π A hn).le) hlt'
  · exact (lt_irrefl _) hlt'

private theorem fp_prefix_mono (b : Fin (bins I π)) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b.val ≤ load (stateAfter I π u) b.val := by
  rw [load_eq_sum_receipts I π b.val t (htu.trans hu), load_eq_sum_receipts I π b.val u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

private theorem fp_bonus_tenth {a : Label I} (ha : 1 / 3 ≤ I.size a) :
    (1 / 10 : ℝ) ≤ modifiedBonus I.size s.d0 s.f1 a := by
  apply le_trans _ (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos a).le)
  unfold bonusFloor
  apply le_max_of_le_right
  exact le_min le_rfl (by linarith)

private theorem fp_small_forces_opening_bonus (hN : s.NormalizedClassTrace)
    {F B : Fin (bins I π)} (hF : F ∈ s.commonBins) (hspec : s.specialBin = some F)
    (hB : B ∈ s.regularBins) (hFB : F < B) {g t : Fin I.n} (hg : finalDest I π g ≠ B)
    (ht : t ∈ receipts I π B.val I.n) (hs : I.size (π t) ≤ 1 / 6) :
    (1 / 5 : ℝ) ≤ retainedBonus I π s.d0 s.f1 {g} B := by
  classical
  have hBc := s.regularBins_subset_common hB
  have hn := ((s.mem_commonBins B).mp hBc).1
  let i := binOpener I π B
  let j := binSecond I π B hn
  have hsmall : I.size (π i) ≤ 1 / 2 := ((s.mem_commonBins B).mp hBc).2.1.resolve_right
    (fun h => hFB.ne (Option.some.inj (hspec.symm.trans h)))
  have hp := s.adjacentPair_of_classPairs hN.classPairs B hn
  have hFopen : IsOpenAt I π F i := by unfold IsOpenAt; rwa [(binOpener_opens I π B).2]
  let h : D1Edge I π F B i j := ⟨hp, hFopen, Or.inl hsmall,
    ((s.mem_commonBins F).mp hF).2.2, ((s.mem_commonBins B).mp hBc).2.2⟩
  obtain ⟨hi, hj⟩ := d1_opening_nonsmall h
  have hne (k : Fin I.n) (hk : k ∈ d1Medium I π B) : t ≠ k := by
    intro e
    exact (not_lt_of_ge (e ▸ hs)) (Finset.mem_filter.mp hk).2
  have hjt : j < t := by
    apply lt_of_le_of_ne _ (hne j hj).symm
    by_contra! hh
    have hmem : t ∈ receipts I π B.val j.val :=
      mem_receipts.mpr ⟨hh, (mem_receipts.mp ht).2⟩
    rw [receipts_before_binSecond I π B hn, Finset.mem_singleton] at hmem
    exact hne i hi hmem
  have hFt : IsOpenAt I π F t := hFopen.trans_le
    (length_mono_between I π ((binOpener_lt_binSecond I π B hn).trans hjt).le t.isLt.le)
  obtain ⟨k, htk, hk, hkn⟩ := later_nonsmall_of_small_common
    (noFitsAfterLast_of_laterRefusal hN.laterRefusal) hFt hFB.ne (fp_receipt_dest ht) h.left_common h.right_common hs
  have hpost : load (stateAfter I π (k.val + 1)) F.val =
      load (stateAfter I π k.val) F.val + I.size (π k) := by
    have he : F.val = destAt I π k := (congrArg Fin.val hk).symm
    rw [load_succ, if_pos he]
  have hfin := fp_prefix_mono F k.isLt le_rfl
  change _ ≤ bfLoad I π F at hfin
  have hklt : load (stateAfter I π k.val) F.val < 2 / 3 := by
    linarith only [h.left_common, hpost, hfin, hkn]
  have hmi := fp_prefix_mono F ((binOpener_lt_binSecond I π B hn).trans (hjt.trans htk)).le k.isLt.le
  have hmj := fp_prefix_mono F (hjt.trans htk).le k.isLt.le
  obtain ⟨hri, hrj⟩ := binOpeningPair_refused I π B F hn hFB hsmall
  have hiB := s.fp_bonus_tenth (a := π i) (by linarith only [hri, hmi, hklt])
  have hjB := s.fp_bonus_tenth (a := π j) (by linarith only [hrj, hmj, hklt])
  have hsub : ({i, j} : Finset (Fin I.n)) ⊆ receipts I π B.val I.n \ {g} := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    have hM : a ∈ d1Medium I π B := ha.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)
    have hR := (Finset.mem_filter.mp hM).1
    exact Finset.mem_sdiff.mpr ⟨hR, fun hg' => hg ((Finset.mem_singleton.mp hg') ▸ fp_receipt_dest hR)⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
    hsub (fun j _ _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
  rw [Finset.sum_pair (binOpener_lt_binSecond I π B hn).ne] at hsum
  change _ ≤ retainedBonus I π s.d0 s.f1 {g} B at hsum
  linarith only [hsum, hiB, hjB]

private theorem fp_weight_eq (B : Fin (bins I π)) : bfWeight I π s.d0 s.f1 B =
    (6 / 5) * bfLoad I π B + ∑ j ∈ receipts I π B.val I.n, modifiedBonus I.size s.d0 s.f1 (π j) := by
  rw [bfWeight, bfLoad, load_eq_sum_receipts I π _ _ le_rfl]
  simp only [itemWeight, Finset.sum_add_distrib, Finset.mul_sum]

private theorem fp_H_pays_delta {z : Label I} (hz : s.d0 = some z) (hH : 6 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) + (6 / 5) * ((1 / 2 : ℝ) - I.size z) ≤
      ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  have hd := sub_nonneg.mpr (s.d0_small z hz)
  let Δ := (1 / 2 : ℝ) - I.size z
  have hb (b : Fin (bins I π)) (hm : b ∈ s.hBins) :
      2 / 5 - (3 / 5) * Δ ≤ ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size s.d0 s.f1 (π j) := by
    let j := binOpener I π b
    apply le_trans _ (Finset.single_le_sum (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
      (fun j _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
      (binOpener_mem I π b))
    change _ ≤ modifiedBonus I.size s.d0 s.f1 (π j)
    rcases s.hBins_opener_isH hm with he | ⟨hh, hf⟩
    · change s.d0 = some (π j) at he
      have he' := Option.some.inj (hz.symm.trans he)
      rw [← he', modifiedBonus, if_pos hz]
    · change s.f1 ≠ some (π j) at hf
      change 1 / 2 < I.size (π j) at hh
      have he : s.d0 ≠ some (π j) := fun he => (not_lt_of_ge (s.d0_small _ he)) hh
      simp only [modifiedBonus, if_neg he, if_neg hf, if_pos hh]
      change 0 ≤ Δ at hd
      linarith only [hd]
  have hs := Finset.sum_le_sum hb
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have he : (∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b) =
      (6 / 5) * (∑ b ∈ s.hBins, bfLoad I π b) +
      ∑ b ∈ s.hBins, ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size s.d0 s.f1 (π j) := by
    simp only [s.fp_weight_eq, Finset.sum_add_distrib, Finset.mul_sum]
  have hvol := s.hBins_load_of_d0 hz
  change _ / 2 + (_ - 2) * Δ ≤ _ at hvol
  have hHR : (6 : ℝ) ≤ s.hBins.card := by exact_mod_cast hH
  have hprod := mul_le_mul_of_nonneg_right hHR hd
  change _ + (6 / 5) * Δ ≤ _
  change 6 * Δ ≤ (s.hBins.card : ℝ) * Δ at hprod
  nlinarith only [hprod, he, hs, hvol]

private theorem fp_small_at_second_impossible {n : ℕ} (hc : s.regularBins.card = n + 1) (hn : 0 < n)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hH : s.hBins.card = opt I)
    {F : Fin (bins I π)} (hFG : s.FreakyCompetitor F (s.regularChain hc 0))
    (hEarly : F < s.regularChain hc (Fin.succ ⟨0, hn⟩)) {t : Fin I.n}
    (ht : t ∈ receipts I π (s.regularChain hc (Fin.succ ⟨0, hn⟩)).val I.n)
    (hs : I.size (π t) ≤ 1 / 6) : False := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let C := s.regularChain hc
  let G := C 0
  let B := C i.succ
  have hF := (s.mem_freakyBins F).mpr ⟨G, hFG⟩
  obtain ⟨_, j₀, g₀, hz, hgt, hg, _, _, hGF⟩ := s.freakyCompetitor_witness hN.classPairs hN.laterRefusal hFG
  have htrace := s.d2Trace_single_freaky hN.classPairs hc hFG hgt hg
  have hne : G ≠ B := (hFG.2.2.2.1.trans hEarly).ne
  have hBonus := s.fp_small_forces_opening_bonus hN hFG.2.1 hFG.1 (s.regularChain_mem hc i.succ)
    hEarly (hg.trans_ne hne) ht hs
  have hremain := s.fr_residue_remaining hc hN hk hmod hres hF i htrace
  -- In the retained chain the omitted edge removes G's scaled load and
  -- the two opening bonuses in B, never the contents of F.
  have hregEq' : d2RegularWeight (π := π) C.toEmbedding {g₀} s.d0 s.f1 =
      (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) - modifiedBonus I.size s.d0 s.f1 (π g₀) := by
    have he := d2_weight_eq_sub_reserved C.toEmbedding {g₀} s.d0 s.f1
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨0, hg⟩)
    rw [Finset.sum_singleton, ← Finset.sum_map Finset.univ C.toEmbedding, s.regularChain_map_univ hc] at he
    exact he
  rw [hregEq'] at hremain
  change _ ≤ _ - ((6 / 5) * bfLoad I π G + retainedBonus I π s.d0 s.f1 {g₀} B) at hremain
  have hgb : 0 ≤ modifiedBonus I.size s.d0 s.f1 (π g₀) := (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π g₀)).le)
  have hFbonus := s.fp_bonus_tenth (a := π (binOpener I π F))
    ((by norm_num : (1 / 3 : ℝ) ≤ 1 / 2).trans
      (s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hFG.1)).le)
  have hFpaid := hFbonus.trans (Finset.single_le_sum (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
    (fun j _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
    (binOpener_mem I π F))
  have hHpaid := s.fp_H_pays_delta hz (by omega)
  have hW : (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) + bfWeight I π s.d0 s.f1 F =
      ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b := by
    have hsum := Finset.sum_union (f := bfWeight I π s.d0 s.f1) s.regular_freaky_disjoint
    rw [s.regular_freaky_union, s.freakyBins_eq_singleton hF, Finset.sum_singleton] at hsum
    exact hsum.symm
  have hCcount : (s.commonBins.card : ℝ) = (n : ℝ) + 2 := by
    have hcount := s.regular_freaky_card
    rw [s.freakyBins_eq_singleton hF, Finset.card_singleton, hc] at hcount
    have hh : s.commonBins.card = n + 2 := by omega
    exact_mod_cast hh
  have hcount : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  linarith only [hres, hremain, hgb, hBonus, hGF, hFpaid, s.fp_weight_eq F, hHpaid,
    hW, hCcount, hcount, s.bigBins_weight, s.classBins_sum_weight, s.bins_weight_le_opt]

private theorem fp_rank_two_of_all_nonsmall {B : Fin (bins I π)}
    (hRank : (d1Medium I π B).card = 2)
    (hmedium : ∀ t ∈ receipts I π B.val I.n, 1 / 6 < I.size (π t)) :
    (receipts I π B.val I.n).card = 2 := by
  have he : d1Medium I π B = receipts I π B.val I.n :=
    Finset.Subset.antisymm (Finset.filter_subset _ _) (fun t ht => Finset.mem_filter.mpr ⟨ht, hmedium t ht⟩)
  rwa [← he]

set_option maxHeartbeats 900000 in
/-- Actual saturated freaky Case 3: the freaky bin opens before the second
regular bin, and every regular successor has rank two (non-small receipts).
The proof does not assume there are no additional small receipts. -/
theorem freaky_parity_cap_actual_rank_two {n : ℕ} (hc : s.regularBins.card = n + 1) (hn : 0 < n)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hH : s.hBins.card = opt I)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    (hEarly : F < s.regularChain hc (Fin.succ ⟨0, hn⟩))
    (hRank : ∀ i : Fin n, (d1Medium I π (s.regularChain hc i.succ)).card = 2) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  have hresN : 10 * bins I π = 17 * opt I + 1 := by
    have h : 10 * (bins I π : ℝ) = 17 * (opt I : ℝ) + 1 := by linarith
    exact_mod_cast h
  have hmod : opt I % 10 = 7 := by omega
  let C := s.regularChain hc
  let G := C 0
  let e : Fin n := ⟨0, hn⟩
  let B := C e.succ
  obtain ⟨G', hFG'⟩ := (s.mem_freakyBins F).mp hF
  obtain ⟨i, hi⟩ := s.regularChain_index hc (s.competitor_regular hFG')
  have hepos (i : Fin (n + 1)) (hi : i ≠ 0) : e.succ ≤ i := by
    have hh : i.val ≠ 0 := fun h => hi (Fin.ext h)
    change 1 ≤ i.val
    omega
  have hi0 : i = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hEarly.le.trans (C.monotone (hepos i hne)))) (hi.symm ▸ hFG'.2.2.2.1)
  have hFG : s.FreakyCompetitor F G := by rwa [← hi, hi0] at hFG'
  have hG := s.competitor_regular hFG
  have hB := s.regularChain_mem hc e.succ
  apply s.freaky_parity_cap_actual_two hN hk hres hH hFG
  · intro D hD
    obtain ⟨j, hj⟩ := s.regularChain_index hc (Finset.mem_of_mem_erase hD)
    have hz : j ≠ 0 := fun h => (Finset.mem_erase.mp hD).1 (by simpa [h, G, C] using hj.symm)
    exact hEarly.trans_le (hj ▸ C.monotone (hepos j hz))
  · intro D hD
    obtain ⟨j, hj⟩ := s.regularChain_index hc (Finset.mem_of_mem_erase hD)
    have hz : j ≠ 0 := fun h => (Finset.mem_erase.mp hD).1 (by simpa [h, G, C] using hj.symm)
    let k : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hkj : k.succ = j := Fin.ext (by have hh := hepos j hz; change 1 ≤ j.val at hh; change j.val - 1 + 1 = j.val; omega)
    have hRankD : (d1Medium I π D).card = 2 := by simpa only [hkj, hj] using hRank k
    apply fp_rank_two_of_all_nonsmall hRankD
    intro t ht
    by_cases hBD : B = D
    · by_contra! hs
      have htB : t ∈ receipts I π B.val I.n := hBD.symm ▸ ht
      exact s.fp_small_at_second_impossible hc hn hN hk hmod hres hH hFG hEarly htB hs
    · have hlt : B < D := lt_of_le_of_ne (hj ▸ C.monotone (hepos j hz)) hBD
      exact s.fp_all_nonsmall_after_rank_two hN hFG.2.2.1 hB (Finset.mem_of_mem_erase hD)
        (hFG.2.2.2.1.trans hEarly) hlt (hRank e) ht

end BFAbsolute.DosaSgall.ClassSelection
