import BFAbsolute.Head.DosaSgallStructureFreakyResidue

/-! Proposition 4.11(ii): reserve the scaled load of the third non-small
terminal item by accounting against the actual terminal opening pair. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

noncomputable def terminalPairMass (b : Fin (bins I π)) (hb : (receipts I π b.val I.n).card ≠ 1) : ℝ :=
  I.size (π (binOpener I π b)) + I.size (π (binSecond I π b hb))

private theorem tr_prior_pair (hp : s.AdjacentClassPairs) {a b : Fin (bins I π)}
    (ha : a ∈ s.commonBins) (hb : b ∈ s.regularBins) (hab : a < b)
    (hn : (receipts I π b.val I.n).card ≠ 1) : 2 < 2 * bfLoad I π a + terminalPairMass b hn := by
  have hcc := ((s.mem_commonBins b).mp (s.regularBins_subset_common hb)).2.2
  have hEdge : D1Edge I π a b (binOpener I π b) (binSecond I π b hn) :=
    ⟨s.adjacentPair_of_classPairs hp b hn, by unfold IsOpenAt; rwa [(binOpener_opens I π b).2],
      s.regular_opening_refusal_branch ha hb hab hn, ((s.mem_commonBins a).mp ha).2.2, hcc⟩
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall hEdge
  unfold terminalPairMass
  linarith [(d1_medium_refusal hEdge hc).2, (d1_medium_refusal hEdge hd).2]

private theorem tr_extra {b : Fin (bins I π)} (hn : (receipts I π b.val I.n).card ≠ 1)
    (hr : 3 ≤ (d1Medium I π b).card) : terminalPairMass b hn + 1 / 6 < bfLoad I π b := by
  classical
  let c := binOpener I π b
  let d := binSecond I π b hn
  have hcd : c ≠ d := (binOpener_lt_binSecond I π b hn).ne
  have he : ∃ j ∈ d1Medium I π b, j ∉ ({c, d} : Finset (Fin I.n)) := by
    by_contra! h
    have hc := Finset.card_le_card (show d1Medium I π b ⊆ {c, d} from h)
    rw [Finset.card_pair hcd] at hc
    omega
  obtain ⟨j, hj, hj'⟩ := he
  have hsub : ({j, c, d} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hj).1, Finset.insert_subset_iff.mpr
      ⟨binOpener_mem I π b, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (binSecond_mem_erase I π b hn))⟩⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => I.size (π i)) hsub (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_insert hj', Finset.sum_pair hcd, ← load_eq_sum_receipts I π _ _ le_rfl] at hs
  change _ ≤ bfLoad I π b at hs
  have hj'' := (Finset.mem_filter.mp hj).2
  change I.size (π c) + I.size (π d) + 1 / 6 < bfLoad I π b
  linarith

private theorem tr_subset_load (T : Finset (Fin (bins I π))) (q : ℝ)
    (h : ∀ b ∈ T, q ≤ bfLoad I π b) : (T.card : ℝ) * q ≤ ∑ b ∈ T, bfLoad I π b := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem tr_split_volume (T : Finset (Fin (bins I π))) :
    (∑ b ∈ T, bfLoad I π b) + (∑ b ∈ Finset.univ \ T, bfLoad I π b) = volume I := by
  classical
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
  exact sum_all_final_loads I π

/-- The pair in the terminal regular bin itself exceeds a half at the
residue. This is proved by the actual volume argument, not by applying
4.5(ii) to a fictitiously truncated trace. -/
theorem tr_terminal_pair_gt_half {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hp : s.AdjacentClassPairs) (hk : 17 ≤ opt I)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    (hL : (receipts I π (s.regularChain hc (Fin.last n)).val I.n).card ≠ 1) :
    1 / 2 < terminalPairMass (s.regularChain hc (Fin.last n)) hL := by
  classical
  by_contra! hhalf
  let L := s.regularChain hc (Fin.last n)
  have hLreg : L ∈ s.regularBins := s.regularChain_mem hc _
  have hLcommon := s.regularBins_subset_common hLreg
  have hFcommon := s.freakyBins_subset_common hF
  have hLF : L ≠ F := fun he => (Finset.mem_sdiff.mp hLreg).2 (he.symm ▸ hF)
  have hNo (b) (hb : b ∈ s.commonBins) : b ∉ s.hBins := fun h =>
    Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ h) hb
  let U := insert F (insert L s.hBins)
  have hu : U.card = s.hBins.card + 2 := by
    rw [show U = _ by rfl, Finset.card_insert_of_notMem (by simp [hLF.symm, hNo F hFcommon]),
      Finset.card_insert_of_notMem (hNo L hLcommon)]
  have hOther (b : Fin (bins I π)) (hb : b ∉ U) : (3 / 4 : ℝ) ≤ bfLoad I π b := by
    have hmem : b ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ b
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_union.mp h with hH | hB
      · exact (hb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hH))).elim
      · linarith [((s.mem_bigBins b).mp hB).2.2]
    · have hc' : b ∈ s.regularBins ∪ s.freakyBins := s.regular_freaky_union.symm ▸ h
      rcases Finset.mem_union.mp hc' with hreg | hfreak
      · obtain ⟨i, rfl⟩ := s.regularChain_index hc hreg
        have hn : i ≠ Fin.last n := fun he => hb (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self L s.hBins))
        have hi : i < Fin.last n := by
          change i.val < n
          have hm : i.val ≠ n := fun he => hn (Fin.ext he)
          have := i.isLt
          omega
        change terminalPairMass L hL ≤ 1 / 2 at hhalf
        linarith [s.tr_prior_pair hp h hLreg ((s.regularChain hc).strictMono hi) hL]
      · rw [s.freakyBins_eq_singleton hF, Finset.mem_singleton] at hfreak
        exact (hb (hfreak ▸ Finset.mem_insert_self F (insert L s.hBins))).elim
  have hU := sum_actual_load_gt_half_card I π U (by omega)
  change _ < ∑ b ∈ U, bfLoad I π b at hU
  have hRest := tr_subset_load (Finset.univ \ U) (3 / 4) (fun b hb => hOther b (Finset.mem_sdiff.mp hb).2)
  have hcount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hCountR : ((Finset.univ \ U).card : ℝ) + (U.card : ℝ) = (bins I π : ℝ) := by
    exact_mod_cast (show (Finset.univ \ U).card + U.card = bins I π by simpa using hcount)
  have hUR : (U.card : ℝ) ≤ (opt I : ℝ) + 2 := by
    exact_mod_cast (show U.card ≤ opt I + 2 by have := s.hBins_card_le_opt; omega)
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  linarith [tr_split_volume (π := π) U, volume_le_opt I]

private theorem tr_edge {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (d₀ f₁ : Option (Label I)) (i : Fin n)
    (hl : 2 / 3 ≤ bfLoad I π (C i.castSucc)) : 1 ≤ d2EdgeCharge (π := π) C E d₀ f₁ i := by
  obtain ⟨c, d, he⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
  obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
  have hx (j : Fin I.n) (hj : j ∈ d1Medium I π (C i.succ) \ E) : j ∈ receipts I π (C i.succ).val I.n \ E :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
  exact charge_successor I π d₀ f₁ E (C i.castSucc) (C i.succ) hl
    ⟨u, v, huv, hx u hu, hx v hv, (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩

private theorem tr_before_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n) : i < Fin.last n := by
  change i.val < n
  have h' : i.val ≠ n := fun he => hi (Fin.ext he)
  have := i.isLt
  omega

private theorem tr_cast_before {n : ℕ} (i : Fin n) : i.castSucc ≠ Fin.last n := fun h =>
  i.isLt.ne (congrArg (fun j : Fin (n + 1) => j.val) h)

/-- Strong D.2 sum with a surrogate terminal scaled charge, whilst keeping
actual edge receipts and loads everywhere. It loses no bonuses when the
extra terminal item is priced as scaled size instead. -/
private theorem tr_sum_truncated {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (d₀ f₁ : Option (Label I)) (mark : Option (Fin (n + 1) × Fin I.n))
    {x pairMass : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hPrior : ∀ i, i ≠ Fin.last n → 2 / 3 + x ≤ bfLoad I π (C i))
    (hTerm : 2 / 3 - 2 * x ≤ pairMass)
    (hGain : 0 ≤ ((3 / 10 : ℝ) * (d2Alpha (π := π) C E mark : ℝ) - 12 / 5) * x) :
    (n + 1 : ℝ) - 1 / 5 ≤ (6 / 5) * pairMass + ∑ i : Fin n, d2EdgeCharge (π := π) C E d₀ f₁ i := by
  classical
  have hpay (i : Fin n) :
      1 + (if i ∈ d2Rank23 (π := π) C E mark then (3 / 5 : ℝ) * x else 0) +
        (if i ∈ d2Rank4 (π := π) C E mark then (3 / 10 : ℝ) * x else 0) ≤
        d2EdgeCharge (π := π) C E d₀ f₁ i := by
    have hl := hPrior i.castSucc (tr_cast_before i)
    have hbase := tr_edge ht d₀ f₁ i (by linarith)
    by_cases he' : d2Eligible (π := π) C E mark i
    · obtain ⟨c, d, he⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
      have hpaid : Disjoint (d1Medium I π (C i.succ)) E :=
        Finset.disjoint_left.mpr fun _ hj => Finset.disjoint_left.mp he'.2.1 (Finset.mem_filter.mp hj).1
      have hD := d1_actual_charge he d₀ f₁ hx hx' hl (hPrior i.succ he'.1) hpaid
      rcases d1_rank_cases he with hr | hr | hr
      · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD.1 (Or.inl hr)
      · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD.1 (Or.inr hr)
      · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD.2 hr
    · simpa [d2Rank23, d2Rank4, he'] using hbase
  have hsum := light_last_weight_sum (Finset.univ : Finset (Fin n)) _ _ (Finset.subset_univ _) (Finset.subset_univ _)
    x ((6 / 5) * pairMass) (d2EdgeCharge (π := π) C E d₀ f₁) (by linarith) (fun i _ => hpay i)
  simp only [Finset.card_univ, Fintype.card_fin, d2Alpha, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hsum hGain
  linarith

/-- A light terminal pair plus a large actual terminal causes no loss in
D.3's alpha count: the five rank-four bins at OPT seventeen leave six
regular/big bins already at or above two thirds. -/
private theorem tr_alpha_of_all_final_large {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    (hh : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b) {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    {E : Finset (Fin I.n)} (hE : E.card ≤ 2)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding E) (mark : Option (Fin (n + 1) × Fin I.n)) :
    8 ≤ d2Alpha (π := π) (s.regularChain hc).toEmbedding E mark := by
  classical
  have hbad : ¬ bins I π ≤ (17 * opt I) / 10 := by
    intro hb
    have hn : 10 * bins I π ≤ 17 * opt I := by omega
    have hR : 10 * (bins I π : ℝ) ≤ 17 * (opt I : ℝ) := by exact_mod_cast hn
    linarith
  have hρ := s.regular_count_actual hN (by omega) hbad 1 (by norm_num) (by linarith)
  rw [hc, Nat.cast_add, Nat.cast_one] at hρ
  by_contra! hα
  have hcases : opt I = 17 ∨ 27 ≤ opt I := by omega
  rcases hcases with h17 | h27
  · have h17R : (opt I : ℝ) = 17 := by exact_mod_cast h17
    have hB : bins I π = 29 := by exact_mod_cast (show (bins I π : ℝ) = 29 by linarith)
    have hρ' : 9 < n + 1 := by exact_mod_cast (show (9 : ℝ) < (n : ℝ) + 1 by linarith)
    have hcount := d2_eligible_count ht mark hE
    have h6 : 6 ≤ (d2Rank23 (π := π) (s.regularChain hc).toEmbedding E mark).card +
        (d2Rank4 (π := π) (s.regularChain hc).toEmbedding E mark).card := by omega
    have h5 := d2_low_alpha_many_rank_four _ _ mark h6 hα
    obtain ⟨A, hA, hAmem, hAv⟩ := d3_choose_rank_four ht mark (m := 5) (by decide) (by decide) h5
    let V := s.regularBins ∪ s.bigBins
    have hdis : Disjoint s.regularBins s.bigBins :=
      (s.classBins_disjoint (c := .common) (d := .big) (by decide)).mono_left s.regularBins_subset_common
    have hV : 11 ≤ V.card := by
      have hH := s.hBins_card_le_opt
      have hcc := s.classified_card
      rw [← s.hBins_card, s.freakyBins_eq_singleton hF, Finset.card_singleton] at hcc
      rw [show V = _ by rfl, Finset.card_union_of_disjoint hdis]
      omega
    have hAV : A ⊆ V := fun b hb => by
      obtain ⟨i, _, rfl⟩ := hAmem b hb
      exact Finset.mem_union_left _ (s.regularChain_mem hc i.succ)
    have hdiff := Finset.card_sdiff_add_card_eq_card hAV
    obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq (show 6 ≤ (V \ A).card by omega)
    have hTvol := tr_subset_load (π := π) T (2 / 3) (fun b hb => by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hT hb)).1 with hr | hB'
      · exact hh b hr
      · linarith [((s.mem_bigBins b).mp hB').2.2])
    rw [hTcard] at hTvol
    have hAT : Disjoint A T := Finset.disjoint_left.mpr (fun b ha hb => (Finset.mem_sdiff.mp (hT hb)).2 ha)
    let U := A ∪ T
    have hUc : U.card = 11 := by rw [show U = _ by rfl, Finset.card_union_of_disjoint hAT, hA, hTcard]
    have hrest := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hrest' : (Finset.univ \ U).card = 18 := by
      simp only [Finset.card_univ, Fintype.card_fin] at hrest
      omega
    have hvol := sum_actual_load_gt_half_card I π (Finset.univ \ U) (by omega)
    change _ < ∑ b ∈ Finset.univ \ U, bfLoad I π b at hvol
    rw [hrest'] at hvol
    have ht' := tr_split_volume (π := π) U
    rw [show U = _ by rfl, Finset.sum_union hAT] at ht'
    linarith [volume_le_opt I]
  · have hkR : (27 : ℝ) ≤ opt I := by exact_mod_cast h27
    have hρN : 12 ≤ n + 1 := by
      have hh' : 11 < n + 1 := by exact_mod_cast (show (11 : ℝ) < (n : ℝ) + 1 by linarith)
      omega
    exact (not_lt_of_ge ((d2_alpha_count ht mark hE).2.1 hρN)) hα

/-- Proposition 4.11(ii) at the freaky residue: a third actual non-small
terminal receipt leaves strictly more than the full regular count after
reserving exceptional bonuses. The terminal opening pair, not its whole
load, controls both D.1 and the terminal scaled contribution. -/
theorem tr_retained_rank_three {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) {E : Finset (Fin I.n)} (hE : E.card ≤ 2)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding E) (mark : Option (Fin (n + 1) × Fin I.n))
    (hr : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card) :
    (n + 1 : ℝ) < d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
  let L := s.regularChain hc (Fin.last n)
  have hLreg : L ∈ s.regularBins := s.regularChain_mem hc _
  have hLn := ((s.mem_commonBins L).mp (s.regularBins_subset_common hLreg)).1
  let p := terminalPairMass L hLn
  have hextra : p + 1 / 6 < bfLoad I π L := tr_extra hLn hr
  have hold (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : 2 / 3 ≤ bfLoad I π (s.regularChain hc i) :=
    s.fr_earlier_F_large_of_rank_three hN.classPairs (s.regularBins_subset_common (s.regularChain_mem hc i))
      hLreg ((s.regularChain hc).strictMono (tr_before_last hi)) hr
  have hbase : (n + 1 : ℝ) - 1 / 5 ≤
      (6 / 5) * p + ∑ i : Fin n, d2EdgeCharge (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 i := by
    by_cases hp : (2 / 3 : ℝ) ≤ p
    · exact tr_sum_truncated ht s.d0 s.f1 mark (x := 0) (by norm_num) (by norm_num)
        (fun i hi => by simpa using hold i hi) (by linarith) (by simp)
    · let x := ((2 / 3 : ℝ) - p) / 2
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hhalf : 1 / 2 < p := s.tr_terminal_pair_gt_half hc hN.classPairs hk hres hF hLn
      have hx' : x ≤ 1 / 12 := by dsimp [x]; linarith
      have hPrior (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : 2 / 3 + x ≤ bfLoad I π (s.regularChain hc i) := by
        have hp' := s.tr_prior_pair hN.classPairs (s.regularBins_subset_common (s.regularChain_mem hc i))
          hLreg ((s.regularChain hc).strictMono (tr_before_last hi)) hLn
        change 2 < 2 * bfLoad I π (s.regularChain hc i) + p at hp'
        dsimp [x]; linarith
      have hα : 8 ≤ d2Alpha (π := π) (s.regularChain hc).toEmbedding E mark := by
        by_cases htL : bfLoad I π L < 2 / 3
        · exact s.fr_residue_terminal_alpha hc hN hk hmod hres hF hE ht mark htL
        · apply s.tr_alpha_of_all_final_large hc hN hk hmod hres _ hF hE ht mark
          intro b hb
          obtain ⟨i, rfl⟩ := s.regularChain_index hc hb
          by_cases he : i = Fin.last n
          · simpa only [he] using le_of_not_gt htL
          · exact hold i he
      have hα' : (8 : ℝ) ≤ (d2Alpha (π := π) (s.regularChain hc).toEmbedding E mark : ℝ) := by exact_mod_cast hα
      exact tr_sum_truncated ht s.d0 s.f1 mark hx hx' hPrior (by dsimp [x]; linarith)
        (mul_nonneg (by linarith) hx)
  have hb : 0 ≤ retainedBonus I π s.d0 s.f1 E (s.regularChain hc 0) :=
    Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [d2_regular_weight_eq]
  change _ < (6 / 5) * bfLoad I π L + _ + retainedBonus I π s.d0 s.f1 E (s.regularChain hc 0)
  linarith

private theorem tr_weight_ge_bonus {b : Fin (bins I π)} {j : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) :
    (6 / 5) * bfLoad I π b + modifiedBonus I.size s.d0 s.f1 (π j) ≤ bfWeight I π s.d0 s.f1 b := by
  unfold bfWeight bfLoad itemWeight
  rw [load_eq_sum_receipts I π _ _ le_rfl, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add_left (Finset.single_le_sum (fun i _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le)) hj) _

/-- A large freaky bin pays one with its single actual reservation. -/
private theorem tr_freaky_local {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) {g₀ : Fin I.n}
    (hR : 1 < bfLoad I π F + I.size (π g₀)) (hFl : 2 / 3 ≤ bfLoad I π F) :
    1 ≤ bfWeight I π s.d0 s.f1 F + modifiedBonus I.size s.d0 s.f1 (π g₀) := by
  obtain ⟨G, hFG⟩ := (s.mem_freakyBins F).mp hF
  let f := binOpener I π F
  have hf := s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hFG.1)
  have hR' : 1 < bfLoad I π F + I.size (π f) := by linarith
  have ha := amortize_two (bfLoad I π F) (I.size (π f)) (I.size (π g₀))
    (modifiedBonus I.size s.d0 s.f1 (π f)) (modifiedBonus I.size s.d0 s.f1 (π g₀)) hFl hR' hR
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π f)).le)
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π g₀)).le)
  linarith [s.tr_weight_ge_bonus (binOpener_mem I π F)]

/-- The actual large-freaky rank-three terminal branch contradicts the
residue, using the full retained regular count. -/
theorem tr_cap_large_freaky_rank_three {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (hFl : 2 / 3 ≤ bfLoad I π F)
    (hr : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card) :
    bins I π ≤ (17 * opt I) / 10 := by
  obtain ⟨i, j₀, g₀, _, hd₀, hg, _, _, hR, _, ht⟩ := s.exists_d2_freaky_data hN hc hF
  have ht' := s.tr_retained_rank_three hc hN hk hmod hres hF (by simp) ht (some (i, g₀)) hr
  rw [d2_weight_eq_sub_reserved (π := π) (s.regularChain hc).toEmbedding {g₀} s.d0 s.f1
    (fun j hj => ⟨i, by simpa only [Finset.mem_singleton.mp hj] using hg⟩), Finset.sum_singleton] at ht'
  have hmap : (∑ j : Fin (n + 1), bfWeight I π s.d0 s.f1 (s.regularChain hc j)) =
      ∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
    rfl
  change _ < (∑ j : Fin (n + 1), bfWeight I π s.d0 s.f1 (s.regularChain hc j)) - _ at ht'
  rw [hmap] at ht'
  have hbad : ¬ bins I π ≤ (17 * opt I) / 10 := by
    intro he
    have hn : 10 * bins I π ≤ 17 * opt I := by omega
    have hx : 10 * (bins I π : ℝ) ≤ 17 * (opt I : ℝ) := by exact_mod_cast hn
    linarith
  have hH := s.hBins_weight_of_d0 hd₀ (by have := s.five_hBins_of_violation (by omega) hbad; omega)
  have hlocal := s.tr_freaky_local hF hR hFl
  have hW := s.classBins_sum_weight
  rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint,
    s.freakyBins_eq_singleton hF, Finset.sum_singleton] at hW
  have hCount := s.classified_card
  rw [← s.hBins_card, s.freakyBins_eq_singleton hF, Finset.card_singleton, hc] at hCount
  have hCountR : (s.hBins.card : ℝ) + s.bigBins.card + ((n : ℝ) + 1) + 1 = (bins I π : ℝ) := by
    exact_mod_cast hCount
  apply cap_of_strict_weight (bins I π) (opt I) _ _ s.bins_weight_le_opt
  linarith [s.bigBins_weight]

private theorem tr_tenth {j : Fin I.n} (hj : 1 / 3 ≤ I.size (π j)) :
    1 / 10 ≤ modifiedBonus I.size s.d0 s.f1 (π j) := by
  apply le_trans _ (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  unfold bonusFloor
  rw [min_eq_left (by linarith)]
  exact le_max_right _ _

private theorem tr_light_freaky_successor (hp : s.AdjacentClassPairs)
    {F b : Fin (bins I π)} (hF : F ∈ s.commonBins) (hb : b ∈ s.regularBins) (hFb : F < b)
    (hl : bfLoad I π F < 2 / 3) : 1 < bfWeight I π s.d0 s.f1 b := by
  classical
  obtain ⟨c, d, he⟩ := s.d1Edge_of_common_regular hp hF hb hFb
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall he
  have hcs : 1 / 3 < I.size (π c) := by linarith [(d1_medium_refusal he hc).2]
  have hds : 1 / 3 < I.size (π d) := by linarith [(d1_medium_refusal he hd).2]
  have hcd : c ≠ d := by intro h'; have h := he.pair.adjacent; rw [h'] at h; omega
  have hsub : ({c, d} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hc).1, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hd).1⟩
  have hSize := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub (fun j _ _ => (I.size_pos (π j)).le)
  have hBonus := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j)) hsub
    (fun j _ _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
  rw [Finset.sum_pair hcd, ← load_eq_sum_receipts I π _ _ le_rfl] at hSize
  change _ ≤ bfLoad I π b at hSize
  rw [Finset.sum_pair hcd] at hBonus
  have hEq : bfWeight I π s.d0 s.f1 b = (6 / 5) * bfLoad I π b +
      ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size s.d0 s.f1 (π j) := by
    simp only [bfWeight, bfLoad, itemWeight, load_eq_sum_receipts I π _ _ le_rfl, Finset.sum_add_distrib, Finset.mul_sum]
  linarith [s.tr_tenth hcs.le, s.tr_tenth hds.le]

private theorem tr_high_compensate {j₀ : Fin I.n} (hd₀ : s.d0 = some (π j₀)) (h5 : 5 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) + (6 / 5) * (1 / 2 - I.size (π j₀)) ≤ ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  classical
  let Δ := (1 / 2 : ℝ) - I.size (π j₀)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (s.d0_small _ hd₀)
  obtain ⟨D, j, hD, hs, hEq⟩ := s.hBins_contains_d0 hd₀
  have hj : j = j₀ := π.injective hEq
  subst j
  have hmemD : j₀ ∈ receipts I π D.val I.n := by rw [hs.1]; exact Finset.mem_singleton_self _
  have hdest : finalDest I π j₀ = D := Fin.ext (mem_receipts.mp hmemD).2.symm
  let bonusMass (b : Fin (bins I π)) := ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size s.d0 s.f1 (π j)
  have hbD : bonusMass D = 2 / 5 - (3 / 5) * Δ := by
    simp only [bonusMass, hs.1, Finset.sum_singleton, modifiedBonus, if_pos hd₀, Δ]
  have h0 (j : Fin I.n) : 0 ≤ modifiedBonus I.size s.d0 s.f1 (π j) :=
    (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  have hrest (b : Fin (bins I π)) (hb : b ∈ s.hBins.erase D) : 2 / 5 ≤ bonusMass b := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    let i := binOpener I π b
    have hn : s.d0 ≠ some (π i) := by
      intro he
      have hj' := π.injective (Option.some.inj (hd₀.symm.trans he))
      have hde := congrArg (finalDest I π) hj'
      rw [hdest, finalDest_binOpener I π b] at hde
      exact hne hde.symm
    have hm := Finset.single_le_sum (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
      (fun j _ => h0 j) (binOpener_mem I π b)
    change modifiedBonus I.size s.d0 s.f1 (π i) ≤ bonusMass b at hm
    rcases s.hBins_opener_isH hb with he | ⟨hh, hf⟩
    · exact (hn he).elim
    · have hf' : s.f1 ≠ some (π i) := hf
      have hh' : 1 / 2 < I.size (π i) := hh
      rw [modifiedBonus, if_neg hn, if_neg hf', if_pos hh'] at hm
      exact hm
  have hB := Finset.sum_le_sum hrest
  simp only [Finset.sum_const, nsmul_eq_mul] at hB
  have hcount : ((s.hBins.erase D).card : ℝ) + 1 = s.hBins.card := by exact_mod_cast Finset.card_erase_add_one hD
  have hsum := Finset.sum_erase_add s.hBins bonusMass hD
  have hl := s.hBins_load_of_d0 hd₀
  change (s.hBins.card : ℝ) / 2 + ((s.hBins.card : ℝ) - 2) * Δ ≤ _ at hl
  have h5R : (5 : ℝ) ≤ s.hBins.card := by exact_mod_cast h5
  have hprod := mul_nonneg (sub_nonneg.mpr h5R) hΔ
  have hSplit (b : Fin (bins I π)) : bfWeight I π s.d0 s.f1 b = (6 / 5) * bfLoad I π b + bonusMass b := by
    simp only [bfWeight, bfLoad, itemWeight, load_eq_sum_receipts I π _ _ le_rfl, Finset.sum_add_distrib, Finset.mul_sum, bonusMass]
  simp only [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + (6 / 5) * Δ ≤ _
  nlinarith only [hl, hprod, hΔ, hB, hsum, hbD, hcount]

/-- A light freaky bin closes directly: the pair `G,F` earns more than
`2−(6/5)Δ`, every other regular bin earns at least one, and the actual
H-family compensates `(6/5)Δ`. No terminal-rank or H-coverage premise. -/
theorem tr_cap_light_freaky (hN : s.NormalizedClassTrace) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (hFl : bfLoad I π F < 2 / 3) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  obtain ⟨G, hFG⟩ := (s.mem_freakyBins F).mp hF
  obtain ⟨_, j₀, g₀, hd₀, _, hg, _, hRf, hGF⟩ := s.freakyCompetitor_witness hN.classPairs hN.laterRefusal hFG
  let Δ := (1 / 2 : ℝ) - I.size (π j₀)
  have hG := s.competitor_regular hFG
  have hFcommon := s.freakyBins_subset_common hF
  have hGcommon := s.regularBins_subset_common hG
  let R := s.regularBins.erase G
  have hafter (b : Fin (bins I π)) (hb : b ∈ R) : F < b := by
    obtain ⟨hbG, hbr⟩ := Finset.mem_erase.mp hb
    have hbc := s.regularBins_subset_common hbr
    have hbF : b ≠ F := fun he => (Finset.mem_sdiff.mp hbr).2 (he.symm ▸ hF)
    apply lt_of_le_of_ne _ hbF.symm
    by_contra! hbf
    rcases lt_or_gt_of_ne hbG with hbg | hgb
    · linarith [(s.freaky_bin_two_predecessors hN.classPairs hN.laterRefusal hF hbc hGcommon hbg hFG.2.2.2.1).1]
    · linarith [(s.freaky_bin_two_predecessors hN.classPairs hN.laterRefusal hF hGcommon hbc hgb hbf).1]
  have hrest : (R.card : ℝ) ≤ ∑ b ∈ R, bfWeight I π s.d0 s.f1 b := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := R)
      (fun b hb => (s.tr_light_freaky_successor hN.classPairs hFcommon
        (Finset.mem_of_mem_erase hb) (hafter b hb) hFl).le)
  have hgM : g₀ ∈ receipts I π G.val I.n := mem_receipts.mpr ⟨g₀.isLt, (congrArg Fin.val hg).symm⟩
  have hf₁ := s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hFG.1)
  have hpay : 2 - (6 / 5) * Δ < bfWeight I π s.d0 s.f1 G + bfWeight I π s.d0 s.f1 F := by
    have hg' := s.tr_tenth (by linarith : 1 / 3 ≤ I.size (π g₀))
    have hf' := s.tr_tenth (by linarith : 1 / 3 ≤ I.size (π (binOpener I π F)))
    dsimp [Δ]
    linarith [s.tr_weight_ge_bonus hgM, s.tr_weight_ge_bonus (binOpener_mem I π F)]
  have hH := s.tr_high_compensate hd₀ (s.five_hBins_of_violation hk hbad)
  have hR := Finset.card_erase_add_one hG
  have hCount := s.classified_card
  rw [← s.hBins_card, s.freakyBins_eq_singleton hF, Finset.card_singleton] at hCount
  have hCountR : (s.hBins.card : ℝ) + s.bigBins.card + (R.card : ℝ) + 2 = (bins I π : ℝ) := by
    change R.card + 1 = s.regularBins.card at hR
    exact_mod_cast (show s.hBins.card + s.bigBins.card + R.card + 2 = bins I π by omega)
  have hW := s.classBins_sum_weight
  rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint, s.freakyBins_eq_singleton hF,
    Finset.sum_singleton, ← Finset.sum_erase_add _ _ hG] at hW
  change (s.hBins.card : ℝ) + (6 / 5) * Δ ≤ _ at hH
  apply cap_of_strict_weight (bins I π) (opt I) _ _ s.bins_weight_le_opt
  linarith [s.bigBins_weight]

/-- Every surviving actual freaky residue has a terminal of rank at most
two. Light `F` is closed independently rather than invoking its large-bin
local payment. -/
theorem tr_terminal_rank_le_two_of_freaky_residue {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) :
    (d1Medium I π (s.regularChain hc (Fin.last n))).card ≤ 2 := by
  have hbad : ¬ bins I π ≤ (17 * opt I) / 10 := by
    intro he
    have hn : 10 * bins I π ≤ 17 * opt I := by omega
    have hx : 10 * (bins I π : ℝ) ≤ 17 * (opt I : ℝ) := by exact_mod_cast hn
    linarith
  by_contra! hr
  by_cases hl : 2 / 3 ≤ bfLoad I π F
  · exact hbad (s.tr_cap_large_freaky_rank_three hc hN hk hmod hres hF hl (by omega))
  · exact hbad (s.tr_cap_light_freaky hN (by omega) hbad hF (lt_of_not_ge hl))

/-- Late-freaky residue, with the terminal rank premise now discharged. -/
theorem tr_cap_late_freaky_residue {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    (hHigh : 17 ≤ s.hBins.card)
    {A B F : Fin (bins I π)} (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) (hF : F ∈ s.freakyBins) :
    bins I π ≤ (17 * opt I) / 10 :=
  s.fr_cap_late_freaky_of_residue hc hN hk hmod hres hHigh ha hb hab hbf hF
    (s.tr_terminal_rank_le_two_of_freaky_residue hc hN hk hmod hres hF)

end BFAbsolute.DosaSgall.ClassSelection
