import BFAbsolute.Head.DosaSgallClassesWeightSplice
import BFAbsolute.Head.DosaSgallStructureLowOpt

/-! Actual class reductions in Appendix E.1. The common-class charge or
terminal opening-pair regime is explicit where it is still needed. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem hBins_weight_strict (hn : 3 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  cases h : s.d0 with
  | none => simpa only [h] using s.hBins_weight_no_d0 h (Finset.card_pos.mp (by omega))
  | some a => simpa only [h] using s.hBins_weight_of_d0 h hn

/-- The terminal-phase common charge needed to exclude the residue. Its
weak final tenth is sufficient because the actual H-family pays strictly. -/
theorem cap_of_common_tenth (hn : 3 ≤ s.hBins.card)
    (hC : (s.commonBins.card : ℝ) - 1 / 10 ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hcount : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  exact cap_of_strict_weight (bins I π) (opt I) (∑ b, bfWeight I π s.d0 s.f1 b)
    (by linarith only [hcount, s.classBins_sum_weight, s.bigBins_weight, s.hBins_weight_strict hn, hC])
    s.bins_weight_le_opt

/-- Under the ordinary common deficit, an actual extra tenth paid strictly
by the H-family excludes the residue, with no second use of the surplus. -/
theorem cap_of_hBins_extra_tenth
    (hH : (s.hBins.card : ℝ) + 1 / 10 < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b)
    (hC : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hcount : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  exact cap_of_strict_weight (bins I π) (opt I) (∑ b, bfWeight I π s.d0 s.f1 b)
    (by linarith only [hcount, s.classBins_sum_weight, s.bigBins_weight, hH, hC]) s.bins_weight_le_opt

/-- Appendix E.1, the huge-first exclusion. In fact the conclusion holds
for every common bin, not only the last regular one. Lemma 4.4(iv) supplies
`7/12 < load H`, including when the common successor has the special huge
opener; this avoids assuming a direct second refusal in that branch. -/
theorem no_hugeFirst_before_common_of_residual_charge (hN : s.NormalizedClassTrace)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hC : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b)
    {H C : Fin (bins I π)} (hH : H ∈ s.hugeFirstBins) (hCbin : C ∈ s.commonBins) : ¬ H < C := by
  intro hHC
  have hload := ((s.mem_commonBins C).mp hCbin).2.2
  let x : ℝ := ((2 / 3 : ℝ) - bfLoad I π C) / 2
  have he : bfLoad I π C = 2 / 3 - 2 * x := by dsimp [x]; ring
  have hp := s.light_before_actual hN.classPairs (noFitsAfterLast_of_laterRefusal hN.laterRefusal)
    (Or.inr hCbin) hHC he
  have Hlarge : 7 / 12 ≤ bfLoad I π H := by dsimp [x] at hp; linarith
  have hcard := s.five_hBins_of_adjacent_violation hN.classPairs hk hbad
  cases hd : s.d0 with
  | none =>
    have hnat : 17 * opt I < 10 * bins I π := by omega
    have hempty := s.hugeFirstBins_empty_of_no_d0 hN.refusedSingleton hd
      (fun c hc => s.common_load_gt_half_of_violation hN hnat hc)
    simp [hempty] at hH
  | some a =>
    have hpay := s.hBins_weight_extra_tenth hd (by omega) ((s.mem_hBins H).mpr (Or.inr hH)) Hlarge
    exact hbad (s.cap_of_hBins_extra_tenth hpay hC)

/-- The two named opening sizes, with no charge from subsequent receipts. -/
noncomputable def openingPairSize (b : Fin (bins I π)) (h : (receipts I π b.val I.n).card ≠ 1) : ℝ :=
  I.size (π (binOpener I π b)) + I.size (π (binSecond I π b h))

theorem residue_edge_unit {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (i : Fin n)
    (h : 2 / 3 ≤ bfLoad I π (s.regularChain hc i.castSucc)) :
    1 ≤ d2EdgeCharge (π := π) (s.regularChain hc).toEmbedding ∅ s.d0 s.f1 i := by
  let D := (s.regularChain hc).toEmbedding
  have ht := s.d2Trace_empty hN.classPairs hc
  obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
  have hlt : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  obtain ⟨a, b, hE⟩ := ht.ordered_edges i.castSucc i.succ hlt
  have he {j} (hj : j ∈ d1Medium I π (D i.succ) \ (∅ : Finset (Fin I.n))) :
      j ∈ receipts I π (D i.succ).val I.n \ (∅ : Finset (Fin I.n)) :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
  exact charge_successor I π s.d0 s.f1 ∅ (D i.castSucc) (D i.succ) h
    ⟨u, v, huv, he hu, he hv, (d1_medium_refusal hE (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal hE (Finset.mem_sdiff.mp hv).1).1⟩

/-- Lemma 4.11(ii)'s recovery step at the actual terminal bin when the
opening pair is already large. Every predecessor load must additionally
pay the ordinary edge (the displayed all-large premise supplies it). A
third non-small receipt is not part of the terminal pair and recovers the
full two tenths from its scaled size alone, independently of its bonus. -/
theorem regular_full_charge_of_large_terminal_pair {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hF : s.freakyBins = ∅)
    (hall : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b)
    (hpair : ∀ h : (receipts I π (s.regularChain hc (Fin.last n)).val I.n).card ≠ 1,
      2 / 3 ≤ openingPairSize (s.regularChain hc (Fin.last n)) h)
    (hrank : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card) :
    (s.commonBins.card : ℝ) ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b := by
  classical
  let C := s.regularChain hc (Fin.last n)
  change 3 ≤ (d1Medium I π C).card at hrank
  have hCr := s.regularChain_mem hc (Fin.last n)
  have hnc := ((s.mem_commonBins C).mp (s.regularBins_subset_common hCr)).1
  let a := binOpener I π C
  let b := binSecond I π C hnc
  have hsub : ¬ d1Medium I π C ⊆ {a, b} := by
    intro h
    have he := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton] at he
    omega
  obtain ⟨j, hj, hnot⟩ := Finset.not_subset.mp hsub
  have hja : j ≠ a := fun he => hnot (by simp [he])
  have hjb : j ≠ b := fun he => hnot (by simp [he])
  have ha : a ∈ receipts I π C.val I.n := binOpener_mem I π C
  have hb : b ∈ receipts I π C.val I.n := Finset.mem_of_mem_erase (binSecond_mem_erase I π C hnc)
  have hj' := Finset.mem_filter.mp hj
  have hset : {j, a, b} ⊆ receipts I π C.val I.n := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hj'.1
    · exact ha
    · exact hb
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => I.size (π k)) hset
    (fun k _ _ => (I.size_pos (π k)).le)
  rw [Finset.sum_insert (by simp [hja, hjb]), Finset.sum_pair (binOpener_lt_binSecond I π C hnc).ne,
    ← load_eq_sum_receipts I π C.val I.n le_rfl] at hsum
  change _ ≤ bfLoad I π C at hsum
  have hp : 2 / 3 ≤ I.size (π a) + I.size (π b) := hpair hnc
  have hterm : (1 : ℝ) < (6 / 5) * bfLoad I π C := by linarith only [hsum, hp, hj'.2]
  let D := (s.regularChain hc).toEmbedding
  have hedges : (n : ℝ) ≤ ∑ i : Fin n, d2EdgeCharge (π := π) D ∅ s.d0 s.f1 i := by
    calc
      (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := ?_
    exact Finset.sum_le_sum fun i _ => s.residue_edge_unit hc hN i (hall _ (s.regularChain_mem hc i.castSucc))
  have hfirst : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (D 0) :=
    Finset.sum_nonneg (fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
  have he := d2_regular_weight_eq (π := π) D ∅ s.d0 s.f1
  have hb : (s.regularBins.card : ℝ) ≤ d2RegularWeight (π := π) D ∅ s.d0 s.f1 := by
    change (1 : ℝ) < (6 / 5) * bfLoad I π (D (Fin.last n)) at hterm
    rw [hc, Nat.cast_add, Nat.cast_one]
    linarith only [he, hedges, hfirst, hterm]
  have hcr : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  rw [hcr]
  rw [s.regularChain_weight_eq_sub_reserved hc ∅ (by simp), Finset.sum_empty, sub_zero] at hb
  exact hb

/-- In this charged regime the actual terminal bin has rank exactly two.
For a light terminal opening pair the missing trimmed D.2 charge is not
inferred from the bound on final loads. -/
theorem terminal_rank_two_of_large_pair {n : ℕ} (hc : s.regularBins.card = n + 1) (hn : 0 < n)
    (hN : s.NormalizedClassTrace) (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hF : s.freakyBins = ∅) (hall : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b)
    (hpair : ∀ h : (receipts I π (s.regularChain hc (Fin.last n)).val I.n).card ≠ 1,
      2 / 3 ≤ openingPairSize (s.regularChain hc (Fin.last n)) h) :
    (d1Medium I π (s.regularChain hc (Fin.last n))).card = 2 := by
  have hlow : 2 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card := by
    let i : Fin n := ⟨n - 1, by omega⟩
    have he : i.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
    obtain ⟨u, v, huv, hu, hv⟩ := (s.d2Trace_empty hN.classPairs hc).paid_two i
    rw [he] at hu hv
    have hsub : {u, v} ⊆ d1Medium I π (s.regularChain hc (Fin.last n)) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (Finset.mem_sdiff.mp hu).1
      · exact (Finset.mem_sdiff.mp hv).1
    simpa [Finset.card_pair huv] using Finset.card_le_card hsub
  by_contra hne
  have hr : 3 ≤ (d1Medium I π (s.regularChain hc (Fin.last n))).card := by omega
  have hfull := s.regular_full_charge_of_large_terminal_pair hc hN hF hall hpair hr
  have hH := s.five_hBins_of_adjacent_violation hN.classPairs hk hbad
  exact hbad (s.cap_of_common_tenth (by omega) (by linarith))

private theorem residue_tenth_of_size {a : Label I} (ha : 1 / 3 ≤ I.size a) :
    (1 / 10 : ℝ) ≤ modifiedBonus I.size s.d0 s.f1 a := by
  have h := bonusFloor_le_modifiedBonus I.size s.d0 s.f1 a (I.size_pos a).le
  have hf : bonusFloor (I.size a) = 1 / 10 := by
    unfold bonusFloor
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  rwa [hf] at h

private theorem residue_bonus_of_receipt {B : Fin (bins I π)} {j : Fin I.n}
    (hj : j ∈ receipts I π B.val I.n) :
    modifiedBonus I.size s.d0 s.f1 (π j) ≤
      ∑ k ∈ receipts I π B.val I.n, modifiedBonus I.size s.d0 s.f1 (π k) :=
  Finset.single_le_sum (fun k _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π k)).le)) hj

private theorem residue_load_plus_later {A : Fin (bins I π)} {j k : Fin I.n}
    (hjk : j < k) (hk : finalDest I π k = A) :
    load (stateAfter I π j.val) A.val + I.size (π k) ≤ bfLoad I π A := by
  have hnot : k ∉ receipts I π A.val j.val := by
    intro h
    exact (not_lt_of_ge hjk.le) (mem_receipts.mp h).1
  have hsub : insert k (receipts I π A.val j.val) ⊆ receipts I π A.val I.n := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨mem_receipts.mpr ⟨k.isLt, (congrArg Fin.val hk).symm⟩, ?_⟩
    intro u hu
    exact mem_receipts.mpr ⟨u.isLt, (mem_receipts.mp hu).2⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => I.size (π u)) hsub
    (fun u _ _ => (I.size_pos (π u)).le)
  rw [Finset.sum_insert hnot, ← load_eq_sum_receipts I π A.val j.val j.isLt.le,
    ← load_eq_sum_receipts I π A.val I.n le_rfl, add_comm] at hh
  exact hh

private theorem residue_refuse_at_opener {A B : Fin (bins I π)} (hAB : A < B) :
    RefusesAt I π A (binOpener I π B) := by
  have h := binOpener_opens I π B
  let j := binOpener I π B
  let i : Fin (stateAfter I π j.val).length := ⟨A.val, h.2.symm ▸ hAB⟩
  change 1 < load (stateAfter I π j.val) i.val + I.size (π j)
  rw [load_eq_get]
  exact (target_eq_none_iff _ _).mp h.1 i

/-- The `B` big branch of the no-late-non-small reduction in E.1. A later
non-small receipt leaves the preceding common bin below two thirds at
`B`'s opening. Its refusal forces `B`'s opener to pay the missing tenth. -/
theorem no_late_nonsmall_after_big_of_residual_charge (hN : s.NormalizedClassTrace)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hC : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b)
    {A B : Fin (bins I π)} (hA : A ∈ s.commonBins) (hB : B ∈ s.bigBins) (hAB : A < B)
    {k : Fin I.n} (hlate : binOpener I π B < k) (hd : finalDest I π k = A) :
    I.size (π k) ≤ 1 / 6 := by
  by_contra! hn
  let j := binOpener I π B
  have hload := ((s.mem_commonBins A).mp hA).2.2
  have hp := residue_load_plus_later hlate hd
  have hr := residue_refuse_at_opener hAB
  change 1 < load (stateAfter I π j.val) A.val + I.size (π j) at hr
  have hbig := ((s.mem_bigBins B).mp hB).2.2
  have hbonus := (s.residue_tenth_of_size (a := π j) (by linarith only [hn, hp, hr, hload])).trans
    (s.residue_bonus_of_receipt (binOpener_mem I π B))
  have htenth : (11 / 10 : ℝ) ≤ bfWeight I π s.d0 s.f1 B := by
    rw [s.bin_weight_eq_scaled_bonus B]
    linarith only [hbig, hbonus]
  have hother : (((s.bigBins.erase B).card : ℕ) : ℝ) ≤ ∑ b ∈ s.bigBins.erase B, bfWeight I π s.d0 s.f1 b :=
    big_bfWeight I π s.d0 s.f1 _ (fun b hb => ((s.mem_bigBins b).mp (Finset.mem_of_mem_erase hb)).2.2)
  have hcardB : (s.bigBins.card : ℝ) = ((s.bigBins.erase B).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_erase_add_one hB).symm
  have hsum := Finset.sum_erase_add s.bigBins (bfWeight I π s.d0 s.f1) hB
  have hH := s.hBins_weight_strict (by have := s.five_hBins_of_adjacent_violation hN.classPairs hk hbad; omega)
  have hcard : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  exact hbad (cap_of_strict_weight (bins I π) (opt I) (∑ b, bfWeight I π s.d0 s.f1 b)
    (by linarith only [htenth, hother, hcardB, hsum, hH, hcard, hC, s.classBins_sum_weight]) s.bins_weight_le_opt)

/-- The `B` regular branch gives the strictly strengthened edge of E.1.
Both opening receipts refuse the same predecessor load (adjacency), while
`A`'s delayed non-small receipt lifts its final load past three quarters.
To turn this local edge into a cap still requires an aggregate that uses
this edge in place of its ordinary unit charge. -/
theorem late_nonsmall_regular_edge_geometry (hN : s.NormalizedClassTrace)
    {A B : Fin (bins I π)} (hA : A ∈ s.commonBins) (hB : B ∈ s.regularBins) (hAB : A < B)
    {k : Fin I.n} (hlate : binOpener I π B < k) (hd : finalDest I π k = A)
    (hn : 1 / 6 < I.size (π k)) (E : Finset (Fin I.n))
    (hfree : ∀ hb : (receipts I π B.val I.n).card ≠ 1,
      binOpener I π B ∉ E ∧ binSecond I π B hb ∉ E) :
    3 / 4 < bfLoad I π A ∧ (11 / 10 : ℝ) < (6 / 5) * bfLoad I π A + retainedBonus I π s.d0 s.f1 E B := by
  let j := binOpener I π B
  have hb := ((s.mem_commonBins B).mp (s.regularBins_subset_common hB)).1
  let j' := binSecond I π B hb
  let y := load (stateAfter I π j.val) A.val
  have hlateLoad : y + I.size (π k) ≤ bfLoad I π A := residue_load_plus_later hlate hd
  have hAl := ((s.mem_commonBins A).mp hA).2.2
  have hBl := ((s.mem_commonBins B).mp (s.regularBins_subset_common hB)).2.2
  have hy : y < 2 / 3 := by linarith only [hlateLoad, hn, hAl]
  have hR := residue_refuse_at_opener hAB
  change 1 < y + I.size (π j) at hR
  have hR' : RefusesAt I π A j' := by
    rcases s.regular_opening_refusal_branch hA hB hAB hb with hsmall | href
    · exact (opening_pair_refuses_of_nonhuge (s.adjacentPair_of_classPairs hN.classPairs B hb)
        (by change A.val < (stateAfter I π j.val).length; rwa [(binOpener_opens I π B).2]) hsmall).2
    · exact href
  have he : j.val + 1 = j'.val := hN.classPairs B hb
  have hdest : destAt I π j = B.val := (mem_receipts.mp (binOpener_mem I π B)).2.symm
  change 1 < load (stateAfter I π j'.val) A.val + I.size (π j') at hR'
  rw [← he, stateAfter_succ, load_step] at hR'
  change 1 < y + (if A.val = destAt I π j then I.size (π j) else 0) + I.size (π j') at hR'
  have hne : A.val ≠ B.val := ne_of_lt (show A.val < B.val from hAB)
  rw [hdest, if_neg hne, add_zero] at hR'
  have hja : j ≠ j' := (binOpener_lt_binSecond I π B hb).ne
  have h1 : j ∈ receipts I π B.val I.n := binOpener_mem I π B
  have h2 : j' ∈ receipts I π B.val I.n := Finset.mem_of_mem_erase (binSecond_mem_erase I π B hb)
  have hset : {j, j'} ⊆ receipts I π B.val I.n := Finset.insert_subset_iff.mpr
    ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
  have hsz := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hset
    (fun j _ _ => (I.size_pos (π j)).le)
  rw [Finset.sum_pair hja, ← load_eq_sum_receipts I π B.val I.n le_rfl] at hsz
  change _ ≤ bfLoad I π B at hsz
  have hy' : 7 / 12 < y := by linarith only [hBl, hsz, hR, hR']
  have hpay : {j, j'} ⊆ receipts I π B.val I.n \ E := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨h1, (hfree hb).1⟩, Finset.singleton_subset_iff.mpr
      (Finset.mem_sdiff.mpr ⟨h2, (hfree hb).2⟩)⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
    hpay (fun j _ _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
  rw [Finset.sum_pair hja] at hsum
  change _ ≤ retainedBonus I π s.d0 s.f1 E B at hsum
  have hj := s.residue_tenth_of_size (a := π j) (by linarith only [hy, hR])
  have hj' := s.residue_tenth_of_size (a := π j') (by linarith only [hy, hR'])
  exact ⟨by linarith only [hy', hlateLoad, hn], by linarith only [hy', hlateLoad, hn, hsum, hj, hj']⟩

theorem late_nonsmall_boosts_regular_edge (hN : s.NormalizedClassTrace)
    {A B : Fin (bins I π)} (hA : A ∈ s.commonBins) (hB : B ∈ s.regularBins) (hAB : A < B)
    {k : Fin I.n} (hlate : binOpener I π B < k) (hd : finalDest I π k = A)
    (hn : 1 / 6 < I.size (π k)) (E : Finset (Fin I.n))
    (hfree : ∀ hb : (receipts I π B.val I.n).card ≠ 1,
      binOpener I π B ∉ E ∧ binSecond I π B hb ∉ E) :
    (11 / 10 : ℝ) < (6 / 5) * bfLoad I π A + retainedBonus I π s.d0 s.f1 E B :=
  (s.late_nonsmall_regular_edge_geometry hN hA hB hAB hlate hd hn E hfree).2

theorem late_nonsmall_regular_predecessor_gt_three_quarters (hN : s.NormalizedClassTrace)
    {A B : Fin (bins I π)} (hA : A ∈ s.commonBins) (hB : B ∈ s.regularBins) (hAB : A < B)
    {k : Fin I.n} (hlate : binOpener I π B < k) (hd : finalDest I π k = A)
    (hn : 1 / 6 < I.size (π k)) : (3 / 4 : ℝ) < bfLoad I π A :=
  (s.late_nonsmall_regular_edge_geometry hN hA hB hAB hlate hd hn ∅ (by simp)).1

/-- In the regular all-large regime the boosted edge substitutes for one
unit edge and suffices to rule out the delayed receipt altogether. No claim
is made here about the corresponding exceptional edge in the light cases. -/
theorem no_late_nonsmall_after_regular_successor_all_large {n : ℕ}
    (hc : s.regularBins.card = n + 1) (hN : s.NormalizedClassTrace)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅)
    (hall : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b)
    (i : Fin n) {j : Fin I.n} (hlate : binOpener I π (s.regularChain hc i.succ) < j)
    (hd : finalDest I π j = s.regularChain hc i.castSucc) : I.size (π j) ≤ 1 / 6 := by
  classical
  by_contra! hn
  let D := (s.regularChain hc).toEmbedding
  let A := D i.castSucc
  let B := D i.succ
  have hA : A ∈ s.commonBins := s.regularBins_subset_common (s.regularChain_mem hc i.castSucc)
  have hB : B ∈ s.regularBins := s.regularChain_mem hc i.succ
  have hab : A < B := (s.regularChain hc).strictMono (by change i.val < i.val + 1; omega)
  have hboost := s.late_nonsmall_boosts_regular_edge hN hA hB hab hlate hd hn ∅ (by simp)
  change (11 / 10 : ℝ) < d2EdgeCharge (π := π) D ∅ s.d0 s.f1 i at hboost
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hrest : (S.card : ℝ) ≤ ∑ j ∈ S, d2EdgeCharge (π := π) D ∅ s.d0 s.f1 j := by
    calc
      (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => s.residue_edge_unit hc hN j (hall _ (s.regularChain_mem hc j.castSucc))
  have hS : (S.card : ℝ) + 1 = (n : ℝ) := by
    have h := Finset.card_erase_add_one (Finset.mem_univ i)
    exact_mod_cast (by simpa [S] using h)
  have htotal := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (d2EdgeCharge (π := π) D ∅ s.d0 s.f1)
    (Finset.mem_univ i)
  change (∑ j ∈ S, d2EdgeCharge (π := π) D ∅ s.d0 s.f1 j) + _ = _ at htotal
  have hfirst : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (D 0) := Finset.sum_nonneg fun j _ =>
    (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  have hlast : 2 / 3 ≤ bfLoad I π (D (Fin.last n)) := hall _ (s.regularChain_mem hc (Fin.last n))
  have hweight := d2_regular_weight_eq (π := π) D ∅ s.d0 s.f1
  have hp : (n : ℝ) + 1 - 1 / 10 ≤ d2RegularWeight (π := π) D ∅ s.d0 s.f1 := by
    linarith only [hrest, hS, htotal, hboost, hfirst, hlast, hweight]
  rw [s.regularChain_weight_eq_sub_reserved hc ∅ (by simp), Finset.sum_empty, sub_zero] at hp
  have hcr : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  apply hbad (s.cap_of_common_tenth (by have := s.five_hBins_of_adjacent_violation hN.classPairs hk hbad; omega) ?_)
  simpa only [hcr, hc, Nat.cast_add, Nat.cast_one] using hp

/-- E.3's no-small consequence, once the preceding common bin has no such
late non-small receipt. This is the precise use of Lemma 4.2(iv). -/
theorem later_common_nonsmall_of_no_late (hN : s.NormalizedClassTrace)
    {A B : Fin (bins I π)} (hA : A ∈ s.commonBins) (hB : B ∈ s.commonBins) (hAB : A < B)
    (hnolate : ∀ k : Fin I.n, binOpener I π B < k → finalDest I π k = A → I.size (π k) ≤ 1 / 6)
    {j : Fin I.n} (hj : j ∈ receipts I π B.val I.n) : 1 / 6 < I.size (π j) := by
  by_contra! hs
  have hop := binOpener_le I π B hj
  have hopen : IsOpenAt I π A j := by
    unfold IsOpenAt
    have hm := length_mono_between I π hop j.isLt.le
    rw [(binOpener_opens I π B).2] at hm
    exact (show A.val < B.val from hAB).trans_le hm
  obtain ⟨k, hjk, hk, hsize⟩ := later_nonsmall_of_small_common
    (noFitsAfterLast_of_laterRefusal hN.laterRefusal) hopen hAB.ne
    (Fin.ext (mem_receipts.mp hj).2.symm) ((s.mem_commonBins A).mp hA).2.2
    ((s.mem_commonBins B).mp hB).2.2 hs
  exact (not_lt_of_ge (hnolate k (hop.trans_lt hjk) hk)) hsize

/-- In the regular all-large branch every successor of the first regular
bin has only non-small receipts. The no-late premise is discharged by the
boosted edge on the actual chain. -/
theorem regular_successor_nonsmall_all_large {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅)
    (hall : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b)
    (i : Fin n) {j : Fin I.n} (hj : j ∈ receipts I π (s.regularChain hc i.succ).val I.n) :
    1 / 6 < I.size (π j) := by
  have hlt : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  exact s.later_common_nonsmall_of_no_late hN
    (s.regularBins_subset_common (s.regularChain_mem hc i.castSucc))
    (s.regularBins_subset_common (s.regularChain_mem hc i.succ))
    ((s.regularChain hc).strictMono hlt)
    (fun _ ht hd => s.no_late_nonsmall_after_regular_successor_all_large hc hN hk hbad hF hall i ht hd) hj

/-- E.3's three-receipt step on the actual clock. If the next opened bin
precludes any delayed non-small receipt in `B`, a non-small third receipt
of `B` precedes that next opener. Then normalization (iv) supplies both
the adjacency and the three distinct rows. Existence and classification of
the next opener are separate hypotheses here. -/
theorem third_receipt_rows_of_no_late (hN : s.NormalizedClassTrace)
    {B C : Fin (bins I π)} (hnext : C.val = B.val + 1)
    (hb : (receipts I π B.val I.n).card ≠ 1) {j : Fin I.n}
    (hj : IsThirdReceipt B hb j) (hfirst : I.size (π (binOpener I π B)) ≤ 1 / 2)
    (hmedium : 1 / 6 < I.size (π j))
    (hnolate : ∀ k : Fin I.n, binOpener I π C < k → finalDest I π k = B → I.size (π k) ≤ 1 / 6) :
    (binSecond I π B hb).val + 1 = j.val ∧
    s.assignment (π (binOpener I π B)) ≠ s.assignment (π (binSecond I π B hb)) ∧
    s.assignment (π (binOpener I π B)) ≠ s.assignment (π j) ∧
    s.assignment (π (binSecond I π B hb)) ≠ s.assignment (π j) := by
  have hle : j ≤ binOpener I π C := by
    by_contra! h
    exact (not_lt_of_ge (hnolate j h hj.1)) hmedium
  have hne : j ≠ binOpener I π C := by
    intro he
    have hBC : B = C := hj.1.symm.trans (he ▸ finalDest_binOpener I π C)
    have := congrArg Fin.val hBC
    omega
  have hearly := lt_of_le_of_ne hle hne
  have hup := length_mono_between I π hearly.le (binOpener I π C).isLt.le
  rw [(binOpener_opens I π C).2, hnext] at hup
  have ho : (binOpener I π B).val < j.val := by
    have hm : binOpener I π B ∈ receipts I π B.val j.val := by rw [hj.2]; simp
    exact (mem_receipts.mp hm).1
  have hd := destAt_lt I π (binOpener I π B)
  have hlow := length_mono_between I π (Nat.succ_le_of_lt ho) j.isLt.le
  have hOp := congrArg Fin.val (finalDest_binOpener I π B)
  change destAt I π (binOpener I π B) = B.val at hOp
  rw [hOp] at hd
  have hlow' : B.val + 1 ≤ (stateAfter I π j.val).length := (Nat.succ_le_of_lt hd).trans hlow
  exact hN.adjacentTriple B hb j hj hfirst (le_antisymm hup hlow')

end BFAbsolute.DosaSgall.ClassSelection
