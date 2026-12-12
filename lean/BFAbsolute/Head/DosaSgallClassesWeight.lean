import BFAbsolute.Head.DosaSgallClasses
import BFAbsolute.Head.DosaSgallNormalize

/-! H-item witnesses, the count bound and checked weight estimates on the
actual §4 bin classes. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

@[simp] theorem mem_hBins (b : Fin (bins I π)) :
    b ∈ s.hBins ↔ b ∈ s.dedicatedBins ∨ b ∈ s.hugeFirstBins := Finset.mem_union

theorem hBins_big_disjoint : Disjoint s.hBins s.bigBins :=
  Finset.disjoint_union_left.mpr ⟨s.classBins_disjoint (by decide), s.classBins_disjoint (by decide)⟩

theorem hBins_big_common_disjoint : Disjoint (s.hBins ∪ s.bigBins) s.commonBins := by
  apply Finset.disjoint_union_left.mpr
  exact ⟨Finset.disjoint_union_left.mpr ⟨s.classBins_disjoint (by decide),
    s.classBins_disjoint (by decide)⟩, s.classBins_disjoint (by decide)⟩

theorem hBins_card : s.hBins.card = s.dedicatedBins.card + s.hugeFirstBins.card :=
  Finset.card_union_of_disjoint (s.classBins_disjoint (by decide))

theorem classBins_card : s.hBins.card + s.bigBins.card + s.commonBins.card = bins I π := by
  rw [← Finset.card_union_of_disjoint s.hBins_big_disjoint,
    ← Finset.card_union_of_disjoint s.hBins_big_common_disjoint, s.classBins_union]
  simp

/-- On a dedicated bin, its sole receipt is its opener. -/
theorem dedicated_receipts {b : Fin (bins I π)} (hb : b ∈ s.dedicatedBins) :
    receipts I π b.val I.n = {binOpener I π b} := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp ((s.mem_dedicatedBins b).mp hb)
  have h : binOpener I π b ∈ ({j} : Finset (Fin I.n)) := hj ▸ binOpener_mem I π b
  exact hj.trans (congrArg (fun a => ({a} : Finset (Fin I.n))) (Finset.mem_singleton.mp h).symm)

/-- Each dedicated bin receives an H-item, instantiated with the selected
`d₀`, `f₁` and optimal assignment. -/
theorem dedicated_hasH {b : Fin (bins I π)} (hb : b ∈ s.dedicatedBins) :
    ReceivesH I π s.d0 s.f1 b :=
  dedicated_receivesH I π s.assignment s.feasible s.d0 s.f1 s.d0_of_small s.small_of_f1
    b (binOpener I π b) (s.dedicated_receipts hb)

/-- Each huge-first bin receives an ordinary huge H-item, namely its opener. -/
theorem hugeFirst_hasH {b : Fin (bins I π)} (hb : b ∈ s.hugeFirstBins) :
    ReceivesH I π s.d0 s.f1 b := by
  obtain ⟨_, hh, hF⟩ := (s.mem_hugeFirstBins b).mp hb
  exact receivesH_of_ordinary_huge I π s.d0 s.f1 b (binOpener I π b)
    (binOpener_mem I π b) hh (fun hf => hF ((s.specialBin_eq_some_iff b).mpr hf))

theorem hBins_hasH {b : Fin (bins I π)} (hb : b ∈ s.hBins) : ReceivesH I π s.d0 s.f1 b :=
  ((s.mem_hBins b).mp hb).elim s.dedicated_hasH s.hugeFirst_hasH

/-- For both classes in `hBins`, the opener itself is an H-item. -/
theorem hBins_opener_isH {b : Fin (bins I π)} (hb : b ∈ s.hBins) :
    IsHItem I.size s.d0 s.f1 (π (binOpener I π b)) := by
  rcases (s.mem_hBins b).mp hb with hd | hh
  · obtain ⟨j, hj, hH⟩ := s.dedicated_hasH hd
    rw [s.dedicated_receipts hd, Finset.mem_singleton] at hj
    rwa [hj] at hH
  · obtain ⟨_, hs, hF⟩ := (s.mem_hugeFirstBins b).mp hh
    exact Or.inr ⟨hs, fun hf => hF ((s.specialBin_eq_some_iff b).mpr hf)⟩

private theorem two_sizes_le_of_mem {α : Type*} [DecidableEq α] {u v : α}
    {S : Finset α} (w : α → ℝ) (hn : ∀ a ∈ S, 0 ≤ w a) (hu : u ∈ S) (hv : v ∈ S)
    (h : u ≠ v) : w u + w v ≤ ∑ a ∈ S, w a := by
  have hsub : {u, v} ⊆ S := by simp [Finset.insert_subset_iff, hu, hv]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun a ha _ => hn a ha)
  rwa [Finset.sum_pair h] at hh

/-- Two distinct labels in one selected optimal row fit together. -/
theorem coRow_sizes_le {a b : Label I} (hne : a ≠ b) (he : s.assignment a = s.assignment b) :
    I.size a + I.size b ≤ 1 := by
  classical
  let U := Finset.univ.filter fun c => s.assignment c = s.assignment a
  have h := two_sizes_le_of_mem I.size (S := U) (fun c _ => (I.size_pos c).le)
    (u := a) (v := b) (by simp [U]) (by simp [U, he]) hne
  exact h.trans (s.feasible (s.assignment a))

/-- At most one H-item can lie in any row of the selected optimum. -/
theorem hItem_unique_in_optRow {a b : Label I} (ha : IsHItem I.size s.d0 s.f1 a)
    (hb : IsHItem I.size s.d0 s.f1 b) (hrow : s.assignment a = s.assignment b) : a = b := by
  rcases ha with hda | ⟨hha, hfa⟩ <;> rcases hb with hdb | ⟨hhb, hfb⟩
  · exact Option.some.inj (hda.symm.trans hdb)
  · exact (hfb (s.f1_of_row a b hda hhb hrow)).elim
  · exact (hfa (s.f1_of_row b a hdb hha hrow.symm)).elim
  · by_contra hn
    linarith [s.coRow_sizes_le hn hrow]

/-- At most one H-item is received by any actual BF bin. -/
theorem hItem_unique_in_bfBin {b : Fin (bins I π)} {j k : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) (hk : k ∈ receipts I π b.val I.n)
    (hHj : IsHItem I.size s.d0 s.f1 (π j)) (hHk : IsHItem I.size s.d0 s.f1 (π k)) : j = k := by
  have hsmall (i l : Fin I.n) (hi : i ∈ receipts I π b.val I.n)
      (hl : l ∈ receipts I π b.val I.n) (hs : s.d0 = some (π i)) : i = l := by
    obtain ⟨c, m, hm, he⟩ := s.small_of_d0 _ hs
    have hmi : m = i := π.injective he
    subst m
    have hic : i ∈ receipts I π c.val I.n := by simp [hm.1]
    have hcb : c = b := Fin.ext ((mem_receipts.mp hic).2.trans (mem_receipts.mp hi).2.symm)
    subst c
    rw [hm.1, Finset.mem_singleton] at hl
    exact hl.symm
  rcases hHj with hdj | ⟨hhj, _⟩
  · exact hsmall j k hj hk hdj
  rcases hHk with hdk | ⟨hhk, _⟩
  · exact (hsmall k j hk hj hdk).symm
  by_contra hn
  have h := two_sizes_le_of_mem (fun i => I.size (π i)) (fun i _ => (I.size_pos (π i)).le) hj hk hn
  rw [← load_eq_sum_receipts I π b.val I.n le_rfl, load_eq_get _ b] at h
  have hc := (prefix_invariant I π I.n).1 _ (List.get_mem _ b) |>.2
  linarith

/-- Lemma 4.4(iii) on the actual classes, via distinct rows of the selected
optimum for their opener H-items. -/
theorem hBins_card_le_opt : s.hBins.card ≤ opt I := by
  classical
  let f (b : Fin (bins I π)) := s.assignment (π (binOpener I π b))
  have hi : Set.InjOn f s.hBins := by
    intro b hb c hc he
    have he' := s.hItem_unique_in_optRow (s.hBins_opener_isH hb) (s.hBins_opener_isH hc) he
    have hopener := π.injective he'
    simpa only [finalDest_binOpener] using congrArg (finalDest I π) hopener
  calc
    s.hBins.card = (s.hBins.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (Finset.univ : Finset (Fin (opt I))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = opt I := by simp

theorem dedicated_add_hugeFirst_le_opt : s.dedicatedBins.card + s.hugeFirstBins.card ≤ opt I := by
  rw [← s.hBins_card]
  exact s.hBins_card_le_opt

/-- The small singleton, when designated, lies in the charged family. -/
theorem hBins_contains_d0 {a : Label I} (ha : s.d0 = some a) :
    ∃ b j, b ∈ s.hBins ∧ SmallSingleton I π b j ∧ π j = a := by
  obtain ⟨b, j, hj, he⟩ := s.small_of_d0 a ha
  exact ⟨b, j, (s.mem_hBins b).mpr (Or.inl ((s.mem_dedicatedBins b).mpr (by simp [hj.1]))), hj, he⟩

/-- Lemma 4.4(ii) on the actual `D ∪ H` set. -/
theorem hBins_load_of_d0 {a : Label I} (ha : s.d0 = some a) :
    (s.hBins.card : ℝ) / 2 + ((s.hBins.card : ℝ) - 2) * (1 / 2 - I.size a) ≤
      ∑ b ∈ s.hBins, bfLoad I π b := by
  obtain ⟨b, j, hb, hj, rfl⟩ := s.hBins_contains_d0 ha
  exact bfLoad_sum_of_d0 I π s.hBins b j hj hb

/-- Lemma 4.8(i) on the actual big bins. -/
theorem bigBins_weight : (s.bigBins.card : ℝ) ≤ ∑ b ∈ s.bigBins, bfWeight I π s.d0 s.f1 b :=
  big_bfWeight I π s.d0 s.f1 s.bigBins (fun b hb => ((s.mem_bigBins b).mp hb).2.2)

/-- Strict `D ∪ H` charge when `d₀` is absent and this family is nonempty. -/
theorem hBins_weight_no_d0 (hd : s.d0 = none) (hne : s.hBins.Nonempty) :
    (s.hBins.card : ℝ) < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  rw [hd]
  exact bfWeight_of_no_d0_strict I π s.f1 s.hBins hne (fun b hb => hd ▸ s.hBins_hasH hb)

/-- Strict `D ∪ H` charge when `d₀` is present and the family has at least
three members. No global cardinality lower bound is assumed proved here. -/
theorem hBins_weight_of_d0 {a : Label I} (ha : s.d0 = some a) (hc : 3 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  obtain ⟨b, j, hb, hj, rfl⟩ := s.hBins_contains_d0 ha
  rw [ha]
  exact bfWeight_of_d0 I π s.f1 s.hBins b j hj hb hc (fun c h => ha ▸ s.hBins_hasH h)

/-- The same selected labels bound the total actual BF weight by the weight
allowance of the selected optimum. -/
theorem bins_weight_le_opt :
    (∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b) ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  rw [sum_bfWeight]
  exact total_weight_le_opt I s.assignment s.feasible s.d0 s.f1 s.d0_small s.f1_huge s.f1_of_row

/-- The extra tenth on the actual `D ∪ H`, given the size and count premises. -/
theorem hBins_weight_extra_tenth {a : Label I} (ha : s.d0 = some a) (hc : 4 ≤ s.hBins.card)
    {b : Fin (bins I π)} (hb : b ∈ s.hBins) (hl : 7 / 12 ≤ bfLoad I π b) :
    (s.hBins.card : ℝ) + 1 / 10 < ∑ c ∈ s.hBins, bfWeight I π s.d0 s.f1 c := by
  obtain ⟨b₀, j, h₀, hj, rfl⟩ := s.hBins_contains_d0 ha
  rw [ha]
  exact bfWeight_extra_tenth_of_d0 I π s.f1 s.hBins b₀ b j hj h₀ hb hc
    (fun c h => ha ▸ s.hBins_hasH h) hl

/-- Splitting the total weight along the four actual classes does not drop
or duplicate any receipt. -/
theorem classBins_sum_weight :
    (∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b) +
      (∑ b ∈ s.bigBins, bfWeight I π s.d0 s.f1 b) +
      (∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) =
      ∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b := by
  rw [← Finset.sum_union s.hBins_big_disjoint,
    ← Finset.sum_union s.hBins_big_common_disjoint, s.classBins_union]

/-- The final load is at least any actual received item's size. -/
theorem bfLoad_ge_receipt {b : Fin (bins I π)} {j : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) : I.size (π j) ≤ bfLoad I π b := by
  unfold bfLoad
  rw [load_eq_sum_receipts I π _ _ le_rfl]
  exact Finset.single_le_sum (fun k _ => (I.size_pos (π k)).le) hj

/-- If `d₀` is absent and common bins are all heavier than half, then all
bins are heavier than half. The common-load premise is explicitly retained. -/
theorem all_loads_gt_half_of_no_d0 (hd : s.d0 = none)
    (hcommon : ∀ b ∈ s.commonBins, 1 / 2 < bfLoad I π b) (b : Fin (bins I π)) :
    1 / 2 < bfLoad I π b := by
  have hmem : b ∈ s.hBins ∪ s.bigBins ∪ s.commonBins := s.classBins_union.symm ▸ Finset.mem_univ b
  rcases Finset.mem_union.mp hmem with h | h
  · rcases Finset.mem_union.mp h with hb | hb
    · rcases (s.mem_hBins b).mp hb with hb | hb
      · rw [bfLoad_singleton I π b (binOpener I π b) (s.dedicated_receipts hb)]
        apply lt_of_not_ge
        intro hs
        simpa [hd] using s.d0_of_small b _ ⟨s.dedicated_receipts hb, hs⟩
      · exact ((s.mem_hugeFirstBins b).mp hb).2.1.trans_le (bfLoad_ge_receipt (binOpener_mem I π b))
    · linarith [((s.mem_bigBins b).mp hb).2.2]
  · exact hcommon b h

/-- The no-`d₀` implication of Lemma 4.5(iii) using the explicit hypotheses
of condition (ii) and the preceding common-load bound. -/
theorem hugeFirstBins_empty_of_no_d0 (hnorm : RefusedReceiptSingleton I π) (hd : s.d0 = none)
    (hcommon : ∀ b ∈ s.commonBins, 1 / 2 < bfLoad I π b) : s.hugeFirstBins = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hded, hh, _⟩ := (s.mem_hugeFirstBins b).mp hb
  let j := binOpener I π b
  have hdj : destAt I π j = b.val := (mem_receipts.mp (binOpener_mem I π b)).2.symm
  have hs := hnorm b j hdj (fun c _ => by linarith [s.all_loads_gt_half_of_no_d0 hd hcommon c])
  exact hded (by simp [hs])

end ClassSelection
end BFAbsolute.DosaSgall
