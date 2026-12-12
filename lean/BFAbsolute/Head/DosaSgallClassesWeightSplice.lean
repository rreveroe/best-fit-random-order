import BFAbsolute.Head.DosaSgallClassesFreaky
import BFAbsolute.Head.DosaSgallStructureCase2
import BFAbsolute.Head.DosaSgallClassCounts

/-! Proposition 4.12 on the actual classes and actual regular chain, in the
branches with a checked retained regular-weight bound. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- The selected-label total weight, shared by the actual BF and OPT sums. -/
noncomputable def classifiedWeight : ℝ := ∑ a : Label I, itemWeight I.size s.d0 s.f1 a

/-- Exact signed accounting for the actual regular set and reservations.
Every reserved position must belong to a regular bin. -/
theorem regularChain_weight_eq_sub_reserved {n : ℕ} (hc : s.regularBins.card = n + 1)
    (E : Finset (Fin I.n)) (hE : ∀ j ∈ E, finalDest I π j ∈ s.regularBins) :
    d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 =
      (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) -
        ∑ j ∈ E, modifiedBonus I.size s.d0 s.f1 (π j) := by
  have ht := d2_weight_eq_sub_reserved (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1
    (fun j hj => by
      obtain ⟨i, hi⟩ := s.regularChain_index hc (hE j hj)
      exact ⟨i, hi.symm⟩)
  calc
    _ = (∑ i : Fin (n + 1), bfWeight I π s.d0 s.f1 (s.regularChain hc i)) -
        ∑ j ∈ E, modifiedBonus I.size s.d0 s.f1 (π j) := ht
    _ = _ := by
      rw [← s.regularChain_map_univ hc, Finset.sum_map]
      rfl

private theorem regular_edge_charge {n : ℕ} (hc : s.regularBins.card = n + 1)
    {E : Finset (Fin I.n)} (h : D2Trace I π (s.regularChain hc).toEmbedding E)
    (i : Fin n) (hl : 2 / 3 ≤ bfLoad I π (s.regularChain hc i.castSucc)) :
    1 ≤ d2EdgeCharge (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 i := by
  have hij : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  obtain ⟨c, d, he⟩ := h.ordered_edges _ _ hij
  obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
  have unpack (j : Fin I.n) (hj : j ∈ d1Medium I π (s.regularChain hc i.succ) \ E) :
      j ∈ receipts I π (s.regularChain hc i.succ).val I.n \ E :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
  exact charge_successor I π s.d0 s.f1 E (s.regularChain hc i.castSucc) (s.regularChain hc i.succ) hl
    ⟨u, v, huv, unpack u hu, unpack v hv, (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩

/-- Proposition 4.11(i), all-large case, directly on the indexed actual
regular chain. Terminal load and first bonus are retained once each. -/
theorem regular_retained_weight_all_large {n : ℕ} (hc : s.regularBins.card = n + 1)
    {E : Finset (Fin I.n)} (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (hl : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b) :
    (s.regularBins.card : ℝ) - 1 / 5 ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
  have he : (n : ℝ) ≤ ∑ i : Fin n, d2EdgeCharge (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 i := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => s.regular_edge_charge hc ht i (hl _ (s.regularChain_mem hc _)))
  have hlast : 2 / 3 ≤ bfLoad I π ((s.regularChain hc).toEmbedding (Fin.last n)) :=
    hl _ (s.regularChain_mem hc (Fin.last n))
  have hfirst : 0 ≤ retainedBonus I π s.d0 s.f1 E ((s.regularChain hc).toEmbedding 0) :=
    Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [d2_regular_weight_eq, hc, Nat.cast_add, Nat.cast_one]
  linarith

/-- Proposition 4.11(i), light-internal case on the actual chain. -/
theorem regular_retained_weight_light_internal {n : ℕ} (hc : s.regularBins.card = n + 1)
    {E : Finset (Fin I.n)} (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (k : Fin n) (hl : bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3) :
    (s.regularBins.card : ℝ) - 1 / 5 <
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
  let x := (2 / 3 : ℝ) - bfLoad I π (s.regularChain hc k.castSucc)
  have hx : 0 < x := sub_pos.mpr hl
  have he : bfLoad I π (s.regularChain hc k.castSucc) = 2 / 3 - x := by simp [x]
  have hh := case2_regular_weight ht k s.d0 s.f1 hx he
  rw [hc, Nat.cast_add, Nat.cast_one]
  linarith only [hx, hh]

/-- At most one actual regular bin is light, from the normalized ordered
edge to the later of any proposed pair. -/
theorem regular_light_card_le_one (h : s.AdjacentClassPairs) :
    (s.regularBins.filter fun b => bfLoad I π b < 2 / 3).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨har, hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbr, hbl⟩ := Finset.mem_filter.mp hb
  have aux (a b : Fin (bins I π)) (ha : a ∈ s.regularBins) (hb : b ∈ s.regularBins)
      (hab : a < b) (hl : bfLoad I π b < 2 / 3) : 2 / 3 < bfLoad I π a := by
    obtain ⟨c, d, he⟩ := s.d1Edge_of_common_regular h (s.regularBins_subset_common ha) hb hab
    let x := ((2 / 3 : ℝ) - bfLoad I π b) / 2
    have hx : 0 < x := div_pos (sub_pos.mpr hl) (by norm_num)
    have hload : bfLoad I π b = 2 / 3 - 2 * x := by dsimp [x]; ring
    linarith only [d1_prior_load_from_light he hload, hx]
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (not_lt_of_ge (aux a b har hbr hlt hbl).le hal).elim
  · exact he
  · exact (not_lt_of_ge (aux b a hbr har hgt hal).le hbl).elim

/-- The Lemma 4.5(iii) H-family lower bound on the actual classes: any
bin below two thirds outside `D ∪ H` is in the light regular singleton or
the freaky singleton. -/
theorem five_hBins_of_adjacent_violation (h : s.AdjacentClassPairs) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) : 5 ≤ s.hBins.card := by
  classical
  let L := s.regularBins.filter fun b => bfLoad I π b < 2 / 3
  let T := s.hBins ∪ (L ∪ s.freakyBins)
  have hT : T.card ≤ s.hBins.card + 2 := by
    have h := (Finset.card_union_le L s.freakyBins).trans (Nat.add_le_add
      (s.regular_light_card_le_one h) s.freakyBins_card_le_one)
    exact (Finset.card_union_le s.hBins _).trans (Nat.add_le_add_left h _)
  refine five_H_bins_of_two_light_others I π hk hbad s.hBins.card T hT (fun b hb => ?_)
  change (2 / 3 : ℝ) ≤ bfLoad I π b
  have he : b ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ b
  rcases Finset.mem_union.mp he with hB | hC
  · rcases Finset.mem_union.mp hB with hh | hbig
    · exact (hb (Finset.mem_union_left _ hh)).elim
    · linarith [((s.mem_bigBins b).mp hbig).2.2]
  · have hcf : b ∈ s.regularBins ∪ s.freakyBins := s.regular_freaky_union.symm ▸ hC
    rcases Finset.mem_union.mp hcf with hreg | hfreak
    · exact le_of_not_gt (fun hl => hb (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hreg, hl⟩))))
    · exact (hb (Finset.mem_union_right _ (Finset.mem_union_right _ hfreak))).elim

/-- The actual big and H-family sums turn the weak common-bin deficit into a
strict total deficit. The strictness comes from `D ∪ H`, not from rounding. -/
theorem classified_weight_of_common (hn : 3 ≤ s.hBins.card)
    (hcommon : (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  have hcount : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  have hweight := s.classBins_sum_weight
  rw [sum_bfWeight] at hweight
  change _ = s.classifiedWeight at hweight
  have hH : (s.hBins.card : ℝ) < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
    cases h : s.d0 with
    | none => simpa only [h] using s.hBins_weight_no_d0 h (Finset.card_pos.mp (by omega))
    | some a => simpa only [h] using s.hBins_weight_of_d0 h hn
  refine ⟨by linarith only [hcount, hweight, hH, s.bigBins_weight, hcommon], ?_⟩
  unfold classifiedWeight
  rw [← sum_bfWeight]
  exact s.bins_weight_le_opt

private theorem common_eq_regular_of_no_freaky (hF : s.freakyBins = ∅) :
    s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]

/-- Proposition 4.12, regular all-large case. No nonempty-chain hypothesis
is needed: an empty common class already satisfies its weak weight bound. -/
theorem classified_weight_regular_all_large (h : s.AdjacentClassPairs) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅)
    (hl : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  apply s.classified_weight_of_common (by have := s.five_hBins_of_adjacent_violation h hk hbad; omega)
  rw [s.common_eq_regular_of_no_freaky hF]
  cases hcard : s.regularBins.card with
  | zero => rw [Finset.card_eq_zero.mp hcard]; norm_num
  | succ n =>
    have ht := s.regular_retained_weight_all_large hcard (s.d2Trace_empty h hcard) hl
    rwa [s.regularChain_weight_eq_sub_reserved hcard ∅ (by simp), Finset.sum_empty, sub_zero, hcard] at ht

/-- Proposition 4.12, regular with a light nonterminal bin. -/
theorem classified_weight_regular_light_internal (h : s.AdjacentClassPairs) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅)
    {n : ℕ} (hc : s.regularBins.card = n + 1) (k : Fin n)
    (hl : bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  apply s.classified_weight_of_common (by have := s.five_hBins_of_adjacent_violation h hk hbad; omega)
  rw [s.common_eq_regular_of_no_freaky hF]
  have ht := s.regular_retained_weight_light_internal hc (s.d2Trace_empty h hc) k hl
  rw [s.regularChain_weight_eq_sub_reserved hc ∅ (by simp), Finset.sum_empty, sub_zero] at ht
  exact ht.le

theorem bin_weight_eq_scaled_bonus (b : Fin (bins I π)) :
    bfWeight I π s.d0 s.f1 b = (6 / 5) * bfLoad I π b +
      ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size s.d0 s.f1 (π j) := by
  unfold bfWeight bfLoad
  rw [load_eq_sum_receipts I π b.val I.n le_rfl]
  simp only [itemWeight, Finset.sum_add_distrib, Finset.mul_sum]

/-- Lemma 4.10(ii) at the actual designated freaky bin: its own weight and
exactly the bonus of the reserved `g₀` pay one. -/
theorem freaky_large_local {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    {g₀ : Fin I.n} (hg : 1 < bfLoad I π F + I.size (π g₀)) (hl : 2 / 3 ≤ bfLoad I π F) :
    1 ≤ bfWeight I π s.d0 s.f1 F + modifiedBonus I.size s.d0 s.f1 (π g₀) := by
  obtain ⟨G, hG⟩ := (s.mem_freakyBins F).mp hF
  let j := binOpener I π F
  have hj : 1 / 2 < I.size (π j) := s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hG.1)
  have hFj : 1 < bfLoad I π F + I.size (π j) := by linarith
  have hcharge := amortize_two (bfLoad I π F) (I.size (π j)) (I.size (π g₀))
    (modifiedBonus I.size s.d0 s.f1 (π j)) (modifiedBonus I.size s.d0 s.f1 (π g₀)) hl hFj hg
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π g₀)).le)
  have hsum := Finset.single_le_sum (f := fun i => modifiedBonus I.size s.d0 s.f1 (π i))
    (fun i _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le)) (binOpener_mem I π F)
  rw [s.bin_weight_eq_scaled_bonus F]
  linarith only [hcharge, hsum]

/-- Regular plus freaky weight accounting. The reserved bonus is subtracted
from the chain, then restored once together with the freaky weight. -/
theorem common_weight_of_freaky_local {n : ℕ} (hc : s.regularBins.card = n + 1)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) {g₀ : Fin I.n}
    (hg : finalDest I π g₀ ∈ s.regularBins)
    (hretained : (s.regularBins.card : ℝ) - 1 / 5 ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding {g₀} s.d0 s.f1)
    (hlocal : 1 ≤ bfWeight I π s.d0 s.f1 F + modifiedBonus I.size s.d0 s.f1 (π g₀)) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b := by
  have hmember : ∀ j ∈ ({g₀} : Finset (Fin I.n)), finalDest I π j ∈ s.regularBins := by
    intro j hj
    simpa only [Finset.mem_singleton.mp hj] using hg
  rw [s.regularChain_weight_eq_sub_reserved hc {g₀} hmember, Finset.sum_singleton] at hretained
  have he := s.freakyBins_eq_singleton hF
  have hcard : (s.regularBins.card : ℝ) + 1 = s.commonBins.card := by
    exact_mod_cast (by simpa only [he, Finset.card_singleton] using s.regular_freaky_card)
  have hsum : (∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) =
      (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) + bfWeight I π s.d0 s.f1 F := by
    rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint, he, Finset.sum_singleton]
  linarith only [hretained, hlocal, hcard, hsum]

/-- Proposition 4.12 with a large freaky bin and a checked retained bound on
its actual singleton-reserved regular chain. -/
theorem classified_weight_freaky_large_of_retained (h : s.AdjacentClassPairs) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {n : ℕ} (hc : s.regularBins.card = n + 1) {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    {g₀ : Fin I.n} (hg : finalDest I π g₀ ∈ s.regularBins) (hgl : 1 < bfLoad I π F + I.size (π g₀))
    (hl : 2 / 3 ≤ bfLoad I π F)
    (hretained : (s.regularBins.card : ℝ) - 1 / 5 ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding {g₀} s.d0 s.f1) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) :=
  s.classified_weight_of_common (by have := s.five_hBins_of_adjacent_violation h hk hbad; omega)
    (s.common_weight_of_freaky_local hc hF hg hretained (s.freaky_large_local hF hgl hl))

/-- Proposition 4.12 with a large freaky bin and an all-large regular chain.
The actual reserved receipt comes from the normalized trace. -/
theorem classified_weight_freaky_all_large (h : s.NormalizedClassTrace) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {n : ℕ} (hc : s.regularBins.card = n + 1) {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    (hFl : 2 / 3 ≤ bfLoad I π F) (hl : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  obtain ⟨i, _, g₀, _, _, hg, _, _, hgl, _, ht⟩ := s.exists_d2_freaky_data h hc hF
  exact s.classified_weight_freaky_large_of_retained h.classPairs hk hbad hc hF
    (hg.symm ▸ s.regularChain_mem hc i) hgl hFl (s.regular_retained_weight_all_large hc ht hl)

/-- Proposition 4.12 with a large freaky bin and a light nonterminal regular
bin. The same reservation is used by the chain and the local charge. -/
theorem classified_weight_freaky_light_internal (h : s.NormalizedClassTrace) (hk : 7 ≤ opt I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {n : ℕ} (hc : s.regularBins.card = n + 1) {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    (hFl : 2 / 3 ≤ bfLoad I π F) (k : Fin n)
    (hl : bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  obtain ⟨i, _, g₀, _, _, hg, _, _, hgl, _, ht⟩ := s.exists_d2_freaky_data h hc hF
  exact s.classified_weight_freaky_large_of_retained h.classPairs hk hbad hc hF
    (hg.symm ▸ s.regularChain_mem hc i) hgl hFl (s.regular_retained_weight_light_internal hc ht k hl).le

/-- A terminal-light regular chain pays the same deficit if the actual D.2
coefficient reaches eight. The low-coefficient branch is not inferred. -/
theorem regular_retained_weight_light_terminal_of_alpha {n : ℕ} (hc : s.regularBins.card = n + 1)
    {E : Finset (Fin I.n)} (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (mark : Option (Fin (n + 1) × Fin I.n))
    (hlow : 1 / 2 ≤ bfLoad I π (s.regularChain hc (Fin.last n)))
    (hhi : bfLoad I π (s.regularChain hc (Fin.last n)) ≤ 2 / 3)
    (hα : 8 ≤ d2Alpha (π := π) (s.regularChain hc).toEmbedding E mark) :
    (s.regularBins.card : ℝ) - 1 / 5 ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
  let x := ((2 / 3 : ℝ) - bfLoad I π (s.regularChain hc (Fin.last n))) / 2
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hhi) (by norm_num)
  have he : bfLoad I π (s.regularChain hc (Fin.last n)) = 2 / 3 - 2 * x := by dsimp [x]; ring
  rw [hc, Nat.cast_add, Nat.cast_one]
  exact (d2_actual_thresholds ht mark s.d0 s.f1 hx hlow he).2 hα

/-- A `BF−0.2` strict deficit yields only the residual equation and residue,
not the cap when the residue is seven. -/
theorem classified_residual_of_weight (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hl : (bins I π : ℝ) - 1 / 5 < s.classifiedWeight)
    (hU : s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ)) :
    10 * bins I π = 17 * opt I + 1 ∧ opt I % 10 = 7 :=
  residual_of_weight (bins I π) (opt I) s.classifiedWeight hbad (by linarith) hU

end ClassSelection
end BFAbsolute.DosaSgall
