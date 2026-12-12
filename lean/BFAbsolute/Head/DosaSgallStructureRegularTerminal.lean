import BFAbsolute.Head.DosaSgallStructureTerminalRank

/-! Proposition 4.11(ii) at the regular residue. The trace stays fixed;
only the terminal scaled contribution is replaced by its actual opening pair. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem rtr_residue_bad (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) :
    ¬ bins I π ≤ (17 * opt I) / 10 := by
  intro hb
  have hn : 10 * bins I π ≤ 17 * opt I := by omega
  have hR : 10 * (bins I π : ℝ) ≤ 17 * (opt I : ℝ) := by exact_mod_cast hn
  linarith

private theorem rtr_before_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n) : i < Fin.last n := by
  change i.val < n
  have h' : i.val ≠ n := fun he => hi (Fin.ext he)
  have := i.isLt
  omega

private theorem rtr_cast_before {n : ℕ} (i : Fin n) : i.castSucc ≠ Fin.last n := fun h =>
  i.isLt.ne (congrArg (fun j : Fin (n + 1) => j.val) h)

private theorem rtr_prior_pair (hp : s.AdjacentClassPairs) {a b : Fin (bins I π)}
    (ha : a ∈ s.commonBins) (hb : b ∈ s.regularBins) (hab : a < b)
    (hn : (receipts I π b.val I.n).card ≠ 1) : 2 < 2 * bfLoad I π a + terminalPairMass b hn := by
  have hcc := ((s.mem_commonBins b).mp (s.regularBins_subset_common hb)).2.2
  have hEdge : D1Edge I π a b (binOpener I π b) (binSecond I π b hn) :=
    ⟨s.adjacentPair_of_classPairs hp b hn, by unfold IsOpenAt; rwa [(binOpener_opens I π b).2],
      s.regular_opening_refusal_branch ha hb hab hn, ((s.mem_commonBins a).mp ha).2.2, hcc⟩
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall hEdge
  unfold terminalPairMass
  linarith [(d1_medium_refusal hEdge hc).2, (d1_medium_refusal hEdge hd).2]

private theorem rtr_extra {b : Fin (bins I π)} (hn : (receipts I π b.val I.n).card ≠ 1)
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

private theorem rtr_subset_load (T : Finset (Fin (bins I π))) (q : ℝ)
    (h : ∀ b ∈ T, q ≤ bfLoad I π b) : (T.card : ℝ) * q ≤ ∑ b ∈ T, bfLoad I π b := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem rtr_split_volume (T : Finset (Fin (bins I π))) :
    (∑ b ∈ T, bfLoad I π b) + (∑ b ∈ Finset.univ \ T, bfLoad I π b) = volume I := by
  classical
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
  exact sum_all_final_loads I π

/-- The actual terminal opening pair in the regular residue exceeds half.
The comparison counts the true loads of all bins, rather than assuming
that Lemma 4.5(ii) transfers to a truncated instance. -/
theorem rtr_terminal_pair_gt_half {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hp : s.AdjacentClassPairs) (hk : 17 ≤ opt I)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hF : s.freakyBins = ∅)
    (hL : (receipts I π (s.regularChain hc (Fin.last n)).val I.n).card ≠ 1) :
    1 / 2 < terminalPairMass (s.regularChain hc (Fin.last n)) hL := by
  classical
  by_contra! hhalf
  let L := s.regularChain hc (Fin.last n)
  have hLreg : L ∈ s.regularBins := s.regularChain_mem hc _
  have hLcommon := s.regularBins_subset_common hLreg
  have hNo : L ∉ s.hBins := fun h =>
    Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ h) hLcommon
  have hcommon : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  let U := insert L s.hBins
  have hu : U.card = s.hBins.card + 1 := Finset.card_insert_of_notMem hNo
  have hOther (b : Fin (bins I π)) (hb : b ∉ U) : (3 / 4 : ℝ) ≤ bfLoad I π b := by
    have hmem : b ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ b
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_union.mp h with hH | hB
      · exact (hb (Finset.mem_insert_of_mem hH)).elim
      · linarith [((s.mem_bigBins b).mp hB).2.2]
    · obtain ⟨i, rfl⟩ := s.regularChain_index hc (hcommon ▸ h)
      have hn : i ≠ Fin.last n := fun he => hb (he ▸ Finset.mem_insert_self L s.hBins)
      change terminalPairMass L hL ≤ 1 / 2 at hhalf
      linarith [s.rtr_prior_pair hp h hLreg ((s.regularChain hc).strictMono (rtr_before_last hn)) hL]
  have hH := s.five_hBins_of_violation (by omega) (rtr_residue_bad hres)
  have hU := sum_actual_load_gt_half_card I π U (by omega)
  change _ < ∑ b ∈ U, bfLoad I π b at hU
  have hRest := rtr_subset_load (Finset.univ \ U) (3 / 4) (fun b hb => hOther b (Finset.mem_sdiff.mp hb).2)
  have hcount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hCountR : ((Finset.univ \ U).card : ℝ) + (U.card : ℝ) = (bins I π : ℝ) := by
    exact_mod_cast (show (Finset.univ \ U).card + U.card = bins I π by simpa using hcount)
  have hUR : (U.card : ℝ) ≤ (opt I : ℝ) + 1 := by
    exact_mod_cast (show U.card ≤ opt I + 1 by have := s.hBins_card_le_opt; omega)
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  linarith [rtr_split_volume (π := π) U, volume_le_opt I]

private theorem rtr_edge {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)}
    (ht : D2Trace I π C ∅) (d₀ f₁ : Option (Label I)) (i : Fin n)
    (hl : 2 / 3 ≤ bfLoad I π (C i.castSucc)) : 1 ≤ d2EdgeCharge (π := π) C ∅ d₀ f₁ i := by
  obtain ⟨c, d, he⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
  obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
  have hx (j : Fin I.n) (hj : j ∈ d1Medium I π (C i.succ) \ ∅) : j ∈ receipts I π (C i.succ).val I.n \ ∅ :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
  exact charge_successor I π d₀ f₁ ∅ (C i.castSucc) (C i.succ) hl
    ⟨u, v, huv, hx u hu, hx v hv, (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩

private theorem rtr_truncated_sum {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)}
    (ht : D2Trace I π C ∅) (d₀ f₁ : Option (Label I))
    {x pairMass : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hPrior : ∀ i, i ≠ Fin.last n → 2 / 3 + x ≤ bfLoad I π (C i))
    (hTerm : 2 / 3 - 2 * x ≤ pairMass)
    (hGain : 0 ≤ ((3 / 10 : ℝ) * (d2Alpha (π := π) C ∅ none : ℝ) - 12 / 5) * x) :
    (n + 1 : ℝ) - 1 / 5 ≤ (6 / 5) * pairMass + ∑ i : Fin n, d2EdgeCharge (π := π) C ∅ d₀ f₁ i := by
  classical
  have hpay (i : Fin n) :
      1 + (if i ∈ d2Rank23 (π := π) C ∅ none then (3 / 5 : ℝ) * x else 0) +
        (if i ∈ d2Rank4 (π := π) C ∅ none then (3 / 10 : ℝ) * x else 0) ≤
        d2EdgeCharge (π := π) C ∅ d₀ f₁ i := by
    have hl := hPrior i.castSucc (rtr_cast_before i)
    have hbase := rtr_edge ht d₀ f₁ i (by linarith)
    by_cases he' : d2Eligible (π := π) C ∅ none i
    · obtain ⟨c, d, he⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
      have hpaid : Disjoint (d1Medium I π (C i.succ)) (∅ : Finset (Fin I.n)) := by simp
      have hD := d1_actual_charge he d₀ f₁ hx hx' hl (hPrior i.succ he'.1) hpaid
      rcases d1_rank_cases he with hr | hr | hr
      · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD.1 (Or.inl hr)
      · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD.1 (Or.inr hr)
      · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD.2 hr
    · simpa [d2Rank23, d2Rank4, he'] using hbase
  have hsum := light_last_weight_sum (Finset.univ : Finset (Fin n)) _ _ (Finset.subset_univ _) (Finset.subset_univ _)
    x ((6 / 5) * pairMass) (d2EdgeCharge (π := π) C ∅ d₀ f₁) (by linarith) (fun i _ => hpay i)
  simp only [Finset.card_univ, Fintype.card_fin, d2Alpha, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hsum hGain
  linarith

/-- The regular residue has alpha at least eight if the terminal rank is
at least three. At OPT seventeen, the cover has twelve bins, so six bins
can be selected outside both the five rank-four bins and the terminal.
Their loads are at least two thirds even if the terminal is light. -/
theorem rtr_alpha_of_terminal_rank_three {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hF : s.freakyBins = ∅)
    (hr : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card) :
    8 ≤ d2Alpha (π := π) (s.regularChain hc).toEmbedding ∅ none := by
  classical
  have hρ := s.regular_count_actual hN (by omega) (rtr_residue_bad hres) 1 (by norm_num) (by linarith)
  rw [hc, Nat.cast_add, Nat.cast_one] at hρ
  by_contra! hα
  have hcases : opt I = 17 ∨ 27 ≤ opt I := by omega
  let C := (s.regularChain hc).toEmbedding
  have ht := s.d2Trace_empty hN.classPairs hc
  rcases hcases with h17 | h27
  · have h17R : (opt I : ℝ) = 17 := by exact_mod_cast h17
    have hB : bins I π = 29 := by exact_mod_cast (show (bins I π : ℝ) = 29 by linarith)
    have hρ' : 9 < n + 1 := by exact_mod_cast (show (9 : ℝ) < (n : ℝ) + 1 by linarith)
    have hcount := d2_eligible_count ht none (by simp)
    change d2Alpha (π := π) C ∅ none < 8 at hα
    have h6 : 6 ≤ (d2Rank23 (π := π) C ∅ none).card + (d2Rank4 (π := π) C ∅ none).card := by
      change n ≤ _ at hcount
      have hh := hcount
      change n ≤ (d2Rank23 (π := π) C ∅ none).card + (d2Rank4 (π := π) C ∅ none).card + 3 at hh
      omega
    have h5 := d2_low_alpha_many_rank_four C ∅ none h6 hα
    obtain ⟨A, hA, hAmem, hAv⟩ := d3_choose_rank_four ht none (m := 5) (by decide) (by decide) h5
    let V := s.regularBins ∪ s.bigBins
    let L := s.regularChain hc (Fin.last n)
    have hdis : Disjoint s.regularBins s.bigBins :=
      (s.classBins_disjoint (c := .common) (d := .big) (by decide)).mono_left s.regularBins_subset_common
    have hV : 12 ≤ V.card := by
      have hH := s.hBins_card_le_opt
      have hcc := s.classified_card
      rw [← s.hBins_card, hF, Finset.card_empty, add_zero] at hcc
      rw [show V = _ by rfl, Finset.card_union_of_disjoint hdis]
      omega
    have hAV : A ⊆ V := fun b hb => by
      obtain ⟨i, _, rfl⟩ := hAmem b hb
      exact Finset.mem_union_left _ (s.regularChain_mem hc i.succ)
    have hdiff := Finset.card_sdiff_add_card_eq_card hAV
    have hdiff' : 7 ≤ (V \ A).card := by omega
    have hE6 : 6 ≤ ((V \ A).erase L).card := by
      by_cases hl : L ∈ V \ A
      · have hh := Finset.card_erase_add_one hl
        omega
      · simpa [Finset.erase_eq_of_notMem hl] using (show 6 ≤ (V \ A).card by omega)
    obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hE6
    have hTvol := rtr_subset_load (π := π) T (2 / 3) (fun b hb => by
      obtain ⟨hbL, hb'⟩ := Finset.mem_erase.mp (hT hb)
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hb').1 with hbr | hB'
      · obtain ⟨i, rfl⟩ := s.regularChain_index hc hbr
        have hi : i ≠ Fin.last n := fun he => hbL (congrArg (s.regularChain hc) he)
        exact s.fr_earlier_F_large_of_rank_three hN.classPairs (s.regularBins_subset_common hbr)
          (s.regularChain_mem hc (Fin.last n)) ((s.regularChain hc).strictMono (rtr_before_last hi)) hr
      · linarith [((s.mem_bigBins b).mp hB').2.2])
    rw [hTcard] at hTvol
    have hAT : Disjoint A T := Finset.disjoint_left.mpr (fun b ha hb => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hT hb))).2 ha)
    let U := A ∪ T
    have hUc : U.card = 11 := by rw [show U = _ by rfl, Finset.card_union_of_disjoint hAT, hA, hTcard]
    have hrest := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hrest' : (Finset.univ \ U).card = 18 := by
      simp only [Finset.card_univ, Fintype.card_fin] at hrest
      omega
    have hvol := sum_actual_load_gt_half_card I π (Finset.univ \ U) (by omega)
    change _ < ∑ b ∈ Finset.univ \ U, bfLoad I π b at hvol
    rw [hrest'] at hvol
    have ht' := rtr_split_volume (π := π) U
    rw [show U = _ by rfl, Finset.sum_union hAT] at ht'
    linarith [volume_le_opt I]
  · have hkR : (27 : ℝ) ≤ opt I := by exact_mod_cast h27
    have hρN : 12 ≤ n + 1 := by
      have hh : 11 < n + 1 := by exact_mod_cast (show (11 : ℝ) < (n : ℝ) + 1 by linarith)
      omega
    exact (not_lt_of_ge ((d2_alpha_count ht none (by simp)).2.1 hρN)) hα

/-- Proposition 4.11(ii), regular residue, with its actual empty reservation
set. Even if the terminal is large, a light opening pair supplies the D.1
load offsets. The extra medium receipt is retained as strict scaled slack. -/
theorem rtr_retained_rank_three {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hF : s.freakyBins = ∅)
    (hr : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card) :
    (n + 1 : ℝ) < d2RegularWeight (π := π) (s.regularChain hc).toEmbedding ∅ s.d0 s.f1 := by
  let L := s.regularChain hc (Fin.last n)
  have hLreg : L ∈ s.regularBins := s.regularChain_mem hc _
  have hLn := ((s.mem_commonBins L).mp (s.regularBins_subset_common hLreg)).1
  let p := terminalPairMass L hLn
  let x := max 0 (((2 / 3 : ℝ) - p) / 2)
  have hx : 0 ≤ x := le_max_left _ _
  have hhalf : 1 / 2 < p := s.rtr_terminal_pair_gt_half hc hN.classPairs hk hres hF hLn
  have hx' : x ≤ 1 / 12 := max_le (by norm_num) (by linarith)
  have hPrior (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : 2 / 3 + x ≤ bfLoad I π (s.regularChain hc i) := by
    have hprev := (s.regularChain hc).strictMono (rtr_before_last hi)
    have hC := s.regularBins_subset_common (s.regularChain_mem hc i)
    have hRankBound := s.fr_earlier_F_large_of_rank_three hN.classPairs hC hLreg hprev hr
    have hPairBound := s.rtr_prior_pair hN.classPairs hC hLreg hprev hLn
    change 2 < 2 * bfLoad I π (s.regularChain hc i) + p at hPairBound
    dsimp [x]
    rcases le_total 0 (((2 / 3 : ℝ) - p) / 2) with hh | hh
    · rw [max_eq_right hh]
      linarith
    · rw [max_eq_left hh]
      linarith
  have hTerm : 2 / 3 - 2 * x ≤ p := by linarith [le_max_right 0 (((2 / 3 : ℝ) - p) / 2)]
  have hα := s.rtr_alpha_of_terminal_rank_three hc hN hk hmod hres hF hr
  have hα' : (8 : ℝ) ≤ (d2Alpha (π := π) (s.regularChain hc).toEmbedding ∅ none : ℝ) := by exact_mod_cast hα
  have hbase := rtr_truncated_sum (s.d2Trace_empty hN.classPairs hc) s.d0 s.f1 hx hx' hPrior hTerm
    (mul_nonneg (by linarith) hx)
  have hextra : p + 1 / 6 < bfLoad I π L := rtr_extra hLn hr
  have hb : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (s.regularChain hc 0) :=
    Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [d2_regular_weight_eq]
  change _ < (6 / 5) * bfLoad I π L + _ + retainedBonus I π s.d0 s.f1 ∅ (s.regularChain hc 0)
  linarith

/-- Any regular residue with a rank-at-least-three terminal already
satisfies the absolute cap. -/
theorem rtr_cap_of_terminal_rank_three {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hF : s.freakyBins = ∅)
    (hr : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card) :
    bins I π ≤ (17 * opt I) / 10 := by
  have ht := s.rtr_retained_rank_three hc hN hk hmod hres hF hr
  rw [d2_weight_eq_sub_reserved (π := π) (s.regularChain hc).toEmbedding ∅ s.d0 s.f1 (by simp),
    Finset.sum_empty, sub_zero] at ht
  have hmap : (∑ i : Fin (n + 1), bfWeight I π s.d0 s.f1 (s.regularChain hc i)) =
      ∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
    rfl
  change _ < (∑ i : Fin (n + 1), bfWeight I π s.d0 s.f1 (s.regularChain hc i)) at ht
  rw [hmap] at ht
  have hHn := s.five_hBins_of_violation (by omega) (rtr_residue_bad hres)
  have hH : (s.hBins.card : ℝ) ≤ ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
    cases he : s.d0 with
    | none => simpa only [he] using (s.hBins_weight_no_d0 he (Finset.card_pos.mp (by omega))).le
    | some a => simpa only [he] using (s.hBins_weight_of_d0 he (by omega)).le
  have hcommon : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  have hW := s.classBins_sum_weight
  rw [hcommon] at hW
  have hCount := s.classBins_card
  rw [hcommon, hc] at hCount
  have hCountR : (s.hBins.card : ℝ) + s.bigBins.card + ((n : ℝ) + 1) = (bins I π : ℝ) := by exact_mod_cast hCount
  apply cap_of_strict_weight (bins I π) (opt I) _ _ s.bins_weight_le_opt
  linarith [s.bigBins_weight]

/-- The terminal bin of any surviving actual regular residue has exactly
two non-small items. In particular its rank bound requires neither an
all-large chain nor a large opening pair. -/
theorem rtr_terminal_rank_two_of_regular_residue {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) (hF : s.freakyBins = ∅) :
    (d1Medium I π (s.regularChain hc (Fin.last n))).card = 2 := by
  have hbad := rtr_residue_bad hres
  have hρ := s.regular_count_actual hN (by omega) hbad 1 (by norm_num) (by linarith)
  rw [hc, Nat.cast_add, Nat.cast_one] at hρ
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  have hlt : (0 : Fin (n + 1)) < Fin.last n := hn
  obtain ⟨c, d, he⟩ := (s.d2Trace_empty hN.classPairs hc).ordered_edges _ _ hlt
  rcases d1_rank_cases he with h2 | h3 | h4
  · exact h2
  · exact (hbad (s.rtr_cap_of_terminal_rank_three hc hN hk hmod hres hF h3.ge)).elim
  · exact (hbad (s.rtr_cap_of_terminal_rank_three hc hN hk hmod hres hF ((by decide : 3 ≤ 4).trans h4.ge))).elim

end BFAbsolute.DosaSgall.ClassSelection
