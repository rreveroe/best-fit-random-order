import BFAbsolute.Head.DosaSgallClassesFreaky
import BFAbsolute.Head.DosaSgallFreakyCharge

/-! Actual trace geometry and charge for Appendix E.2, Case 1. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem e2_load_mono (b : Fin (bins I π)) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b.val ≤ load (stateAfter I π u) b.val := by
  rw [load_eq_sum_receipts I π b.val t (htu.trans hu), load_eq_sum_receipts I π b.val u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

private theorem e2_refused_final {b : Fin (bins I π)} {j : Fin I.n} (hj : RefusesAt I π b j) :
    1 < bfLoad I π b + I.size (π j) :=
  hj.trans_le (add_le_add_right (e2_load_mono b j.isLt.le le_rfl) _)

private theorem e2_open_of_positive {b : Fin (bins I π)} {j : Fin I.n}
    (h : 0 < load (stateAfter I π j.val) b.val) : IsOpenAt I π b j := by
  unfold IsOpenAt
  by_contra! hb
  rw [load_eq_zero_of_ge _ hb] at h
  exact (lt_irrefl _) h

private theorem e2_earlier_one_high {A B : Fin (bins I π)} {j : Fin I.n}
    (hab : A < B) (hb : (receipts I π B.val I.n).card ≠ 1)
    (hs : I.size (π (binOpener I π B)) ≤ 1 / 2) (ht : binSecond I π B hb < j) :
    2 / 3 ≤ load (stateAfter I π j.val) A.val ∨ 2 / 3 ≤ load (stateAfter I π j.val) B.val := by
  classical
  let c := binOpener I π B
  let d := binSecond I π B hb
  have hcd : c < d := binOpener_lt_binSecond I π B hb
  have hr := binOpeningPair_refused I π B A hb hab hs
  have hmc := e2_load_mono (π := π) A (hcd.trans ht).le j.isLt.le
  have hmd := e2_load_mono (π := π) A ht.le j.isLt.le
  have hsub : ({c, d} : Finset (Fin I.n)) ⊆ receipts I π B.val j.val := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨mem_receipts.mpr ⟨hcd.trans ht, (mem_receipts.mp (binOpener_mem I π B)).2⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr (mem_receipts.mpr ⟨ht,
      (mem_receipts.mp (Finset.mem_of_mem_erase (binSecond_mem_erase I π B hb))).2⟩)
  have hb' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => I.size (π i)) hsub
    (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_pair hcd.ne, ← load_eq_sum_receipts I π _ _ j.isLt.le] at hb'
  by_contra! hsmall
  linarith [hr.1, hr.2, hsmall.1, hsmall.2]

/-- When `F` opens after two actual common predecessors, it receives no
small item. The predecessor opening pair forces one predecessor high; a
small arrival sent to `F` would make `F` a second already-high common bin. -/
theorem e2_late_freaky_nonsmall (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {A B F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) {j : Fin I.n} (hj : finalDest I π j = F) :
    1 / 6 < I.size (π j) := by
  obtain ⟨G, hg⟩ := (s.mem_freakyBins F).mp hF
  have hB := (s.mem_commonBins B).mp hb
  have hnf : s.specialBin ≠ some B := fun he => hbf.ne (Option.some.inj (he.symm.trans hg.1))
  have hs := hB.2.1.resolve_right hnf
  have hFle : binOpener I π F ≤ j := binOpener_le I π F (mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val hj).symm⟩)
  have htime := (s.second_lt_later_opener hn hbf hB.1).trans_le hFle
  have hhigh := e2_earlier_one_high hab hB.1 hs htime
  by_contra! hsmall
  have aux (b : Fin (bins I π)) (hbn : b ≠ F) (hbc : b ∈ s.commonBins)
      (hHigh : 2 / 3 ≤ load (stateAfter I π j.val) b.val) : False := by
    have hopen := e2_open_of_positive (by linarith : 0 < load (stateAfter I π j.val) b.val)
    have hbvol := ((s.mem_commonBins b).mp hbc).2.2
    have hFvol := ((s.mem_commonBins F).mp (s.freakyBins_subset_common hF)).2.2
    have hmax := small_receipt_max_common hopen hbvol hsmall
    rw [hj] at hmax
    exact (not_lt_of_ge hsmall) (no_small_with_two_high_common (noFitsAfterLast_of_laterRefusal hv)
      hbn hbvol hFvol hHigh (hHigh.trans hmax))
  exact hhigh.elim (aux A (hab.trans hbf).ne ha) (aux B hbf.ne hb)

/-- The actual late freaky bin consists precisely of `f₁` and `f₂`.
A huge opener and three non-small items would exceed its common-bin load. -/
theorem e2_late_freaky_receipts (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {A B F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) (hfn : (receipts I π F.val I.n).card ≠ 1) :
    receipts I π F.val I.n = {binOpener I π F, binSecond I π F hfn} := by
  classical
  let c := binOpener I π F
  let d := binSecond I π F hfn
  have hc : c ∈ receipts I π F.val I.n := binOpener_mem I π F
  have hd : d ∈ receipts I π F.val I.n := Finset.mem_of_mem_erase (binSecond_mem_erase I π F hfn)
  have hcd : c ≠ d := (binOpener_lt_binSecond I π F hfn).ne
  have hhuge : 1 / 2 < I.size (π c) := by
    obtain ⟨G, hg⟩ := (s.mem_freakyBins F).mp hF
    exact s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hg.1)
  change receipts I π F.val I.n = {c, d}
  apply Finset.Subset.antisymm _ (Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩)
  intro j hj
  by_contra! hj'
  have hjc : j ≠ c := fun he => hj' (by simp [he])
  have hjd : j ≠ d := fun he => hj' (by simp [he])
  have hsub : ({j, c, d} : Finset (Fin I.n)) ⊆ receipts I π F.val I.n :=
    Finset.insert_subset_iff.mpr ⟨hj, Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub
    (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_insert (by simp [hjc, hjd] : j ∉ ({c, d} : Finset (Fin I.n))), Finset.sum_pair hcd,
    ← load_eq_sum_receipts I π _ _ le_rfl] at hsum
  change _ ≤ bfLoad I π F at hsum
  have hs (i : Fin I.n) (hi : i ∈ receipts I π F.val I.n) : 1 / 6 < I.size (π i) :=
    s.e2_late_freaky_nonsmall hn hv hF ha hb hab hbf (Fin.ext (mem_receipts.mp hi).2.symm)
  linarith [hs j hj, hs d hd, ((s.mem_commonBins F).mp (s.freakyBins_subset_common hF)).2.2]

/-- E.2's two actual successor refusals in both `G` and `F`. If `F` opens
first, BF refuses both at their actual arrivals. Otherwise both refusals
in `G` already hold by the time `F` opens. `G` fits `f₂`, so BF maximality
bounds its load at that time by the huge opener of `F`. No strict tie
assumption is needed for the latter comparison. -/
theorem e2_successor_pair_refuses (hn : s.AdjacentClassPairs)
    {F G S : Fin (bins I π)} (hFG : s.FreakyCompetitor F G) (hS : S ∈ s.regularBins) (hGS : G < S)
    (hsn : (receipts I π S.val I.n).card ≠ 1) :
    let c := binOpener I π S
    let d := binSecond I π S hsn
    RefusesAt I π G c ∧ RefusesAt I π G d ∧
      1 < bfLoad I π F + I.size (π c) ∧ 1 < bfLoad I π F + I.size (π d) := by
  have hFf : F ∈ s.freakyBins := (s.mem_freakyBins F).mpr ⟨G, hFG⟩
  have hFS : F ≠ S := by
    intro he; exact (Finset.mem_sdiff.mp hS).2 (he ▸ hFf)
  have hns : I.size (π (binOpener I π S)) ≤ 1 / 2 :=
    ((s.mem_commonBins S).mp (s.regularBins_subset_common hS)).2.1.resolve_right
      (fun he => hFS (Option.some.inj (hFG.1.symm.trans he)))
  have hG := binOpeningPair_refused I π S G hsn hGS hns
  refine ⟨hG.1, hG.2, ?_⟩
  rcases lt_or_gt_of_ne hFS with hbefore | hafter
  · have hR := binOpeningPair_refused I π S F hsn hbefore hns
    exact ⟨e2_refused_final hR.1, e2_refused_final hR.2⟩
  · let f₁ := binOpener I π F
    obtain ⟨hfn, hfit⟩ := hFG.2.2.2.2
    let f₂ := binSecond I π F hfn
    have hf₁f₂ : f₁ < f₂ := binOpener_lt_binSecond I π F hfn
    have hg₁ : IsOpenAt I π G f₁ := by
      unfold IsOpenAt
      rw [(binOpener_opens I π F).2]
      exact hFG.2.2.2.1
    have hg₂ : IsOpenAt I π G f₂ := hg₁.trans_le (length_mono_between I π hf₁f₂.le f₂.isLt.le)
    have hmax := fit_load_le_destination hg₂ (le_of_not_gt hfit)
    rw [(s.adjacentPair_of_classPairs hn F hfn).second_dest,
      load_eq_sum_receipts I π F.val f₂.val f₂.isLt.le, receipts_before_binSecond I π F hfn,
      Finset.sum_singleton] at hmax
    have hx := (e2_load_mono (π := π) G hf₁f₂.le f₂.isLt.le).trans
      (hmax.trans (bfLoad_ge_receipt (binOpener_mem I π F)))
    have htime₂ := s.second_lt_later_opener hn hafter hsn
    have htime₁ := (binOpener_lt_binSecond I π S hsn).trans htime₂
    have hl₁ := e2_load_mono (π := π) G htime₁.le f₁.isLt.le
    have hl₂ := e2_load_mono (π := π) G htime₂.le f₁.isLt.le
    exact ⟨by linarith [hG.1], by linarith [hG.2]⟩

/-- The actual freaky witness gives the needed lower bound on `G` even
when it is light. This follows directly from `s(G)+s(F)>1+d₀` and
`s(F)<5/6`, so no strict comparison of tied preloads is used. -/
theorem e2_light_G_lower {F G : Fin (bins I π)} (hFG : s.FreakyCompetitor F G)
    {j₀ : Fin I.n} (hpair : 1 + I.size (π j₀) < bfLoad I π F + bfLoad I π G) :
    2 / 3 - (1 / 2 - I.size (π j₀)) < bfLoad I π G := by
  linarith [((s.mem_commonBins F).mp hFG.2.1).2.2]

/-- If `G` has an earlier common predecessor, its two opening items and
the later freaky witness certify rank at least three. In particular this
can be used when `G` is terminal and `F` opens after the second regular bin. -/
theorem e2_G_rank_ge_three (hn : s.AdjacentClassPairs) {A F G : Fin (bins I π)}
    (hFG : s.FreakyCompetitor F G) (hA : A ∈ s.commonBins) (ha : A < G)
    {hF : (receipts I π F.val I.n).card ≠ 1} {g₀ : Fin I.n}
    (ht : binSecond I π F hF < g₀) (hg : finalDest I π g₀ = G)
    (hr : 1 < bfLoad I π F + I.size (π g₀)) : 3 ≤ (d1Medium I π G).card := by
  classical
  have hG := s.competitor_regular hFG
  obtain ⟨c, d, he⟩ := s.d1Edge_of_common_regular hn hA hG ha
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall he
  have hc' : c = binOpener I π G := by
    -- Any actual opening clock for this bin is unique.
    have hc₀ := (binOpener_opens I π G).2
    have hdest : destAt I π c = G.val := congrArg Fin.val he.pair.first_dest
    have hd₀ : destAt I π (binOpener I π G) = G.val := congrArg Fin.val (finalDest_binOpener I π G)
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := length_mono_between I π (Nat.succ_le_of_lt hlt) (binOpener I π G).isLt.le
      have h' := (destAt_lt I π c).trans_le hm
      rw [hdest, hc₀] at h'
      exact (lt_irrefl _) h'
    · have hm := length_mono_between I π (Nat.succ_le_of_lt hlt) c.isLt.le
      have h' := (destAt_lt I π (binOpener I π G)).trans_le hm
      rw [hd₀, ← he.pair.opens] at h'
      exact (lt_irrefl _) h'
  have hcF : c < binOpener I π F := hc'.symm ▸ binOpener_strictMono I π hFG.2.2.2.1
  have hdg : d < g₀ := by
    have ha' := he.pair.adjacent
    have hFt := (binOpener_lt_binSecond I π F hF).trans ht
    change d.val < g₀.val
    omega
  have hcd : c < d := by have h := he.pair.adjacent; change c.val < d.val; omega
  have hgM : g₀ ∈ d1Medium I π G := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_receipts.mpr ⟨g₀.isLt, (congrArg Fin.val hg).symm⟩,
      by linarith [((s.mem_commonBins F).mp hFG.2.1).2.2]⟩
  have hsub : ({c, d, g₀} : Finset (Fin I.n)) ⊆ d1Medium I π G := by
    simp [Finset.insert_subset_iff, hc, hd, hgM]
  have hs := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hcd.ne, (hcd.trans hdg).ne]), Finset.card_pair hdg.ne] at hs
  exact hs

/-- Verified E.2 local splice on the actual bins. It restores exactly
scaled `G`, the paid bonus of the successor, the reserved `g₀` bonus,
and the full freaky-bin weight (with no duplication of `f₁` or `f₂`). -/
theorem e2_local_charge (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {A B F G S : Fin (bins I π)} (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) (hFG : s.FreakyCompetitor F G) (hS : S ∈ s.regularBins) (hGS : G < S)
    {j₀ g₀ : Fin I.n} (hd₀ : s.d0 = some (π j₀)) (hg : finalDest I π g₀ = G)
    (hR : 1 < bfLoad I π F + I.size (π g₀))
    (hGF : 1 + I.size (π j₀) < bfLoad I π F + bfLoad I π G) :
    21 / 10 - (12 / 5) * (1 / 2 - I.size (π j₀)) <
      (6 / 5) * bfLoad I π G + retainedBonus I π s.d0 s.f1 {g₀} S +
        modifiedBonus I.size s.d0 s.f1 (π g₀) + bfWeight I π s.d0 s.f1 F := by
  classical
  let Δ := (1 / 2 : ℝ) - I.size (π j₀)
  let bonus (j : Fin I.n) := modifiedBonus I.size s.d0 s.f1 (π j)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (s.d0_small _ hd₀)
  have hF := (s.mem_freakyBins F).mpr ⟨G, hFG⟩
  have hfn := ((s.mem_commonBins F).mp hFG.2.1).1
  let f₁ := binOpener I π F
  let f₂ := binSecond I π F hfn
  have h12 : f₁ ≠ f₂ := (binOpener_lt_binSecond I π F hfn).ne
  have hFrec : receipts I π F.val I.n = {f₁, f₂} := s.e2_late_freaky_receipts hn hv hF ha hb hab hbf hfn
  have hFload : bfLoad I π F = I.size (π f₁) + I.size (π f₂) := by
    rw [bfLoad, load_eq_sum_receipts I π _ _ le_rfl, hFrec, Finset.sum_pair h12]
  have hf₁ : s.f1 = some (π f₁) := (s.specialBin_eq_some_iff F).mp hFG.1
  have hh := s.f1_huge _ hf₁
  obtain ⟨a, hd, he⟩ := s.row_of_f1 _ hf₁
  have haj : a = π j₀ := Option.some.inj (hd.symm.trans hd₀)
  have hne : π j₀ ≠ π f₁ := fun hj => by linarith [congrArg I.size hj, s.d0_small _ hd₀]
  have hrow := s.coRow_sizes_le hne (by simpa only [haj] using he)
  have hFlarge := (s.freaky_bin_two_predecessors hn hv hF ha hb hab hbf).1
  have hfloor (j : Fin I.n) : bonusFloor (I.size (π j)) ≤ bonus j :=
    bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le
  have hmax := freaky_max_charge Δ (bfLoad I π G) (bfLoad I π F) (I.size (π g₀)) (I.size (π f₂))
    (bonus g₀) (bonus f₂) hΔ (by dsimp [Δ]; linarith) (by dsimp [Δ]; linarith) (hfloor g₀) (hfloor f₂)
  have hsn := ((s.mem_commonBins S).mp (s.regularBins_subset_common hS)).1
  let c := binOpener I π S
  let d := binSecond I π S hsn
  obtain ⟨hGc, hGd, hFc, hFd⟩ := s.e2_successor_pair_refuses hn hFG hS hGS hsn
  have hMinRef {j : Fin I.n} (hG : RefusesAt I π G j) (hF : 1 < bfLoad I π F + I.size (π j)) :
      1 < min (bfLoad I π G) (bfLoad I π F) + I.size (π j) := by
    rcases le_total (bfLoad I π G) (bfLoad I π F) with h | h
    · rw [min_eq_left h]
      exact e2_refused_final hG
    · simpa only [min_eq_right h] using hF
  have hmin := freaky_min_charge Δ (bfLoad I π G) (bfLoad I π F) (I.size (π c)) (I.size (π d))
    (bonus c) (bonus d) hΔ (s.e2_light_G_lower hFG hGF).le hFlarge.le
    (hMinRef hGc hFc) (hMinRef hGd hFd) (hfloor c) (hfloor d)
  have hmin' : 1 - (6 / 5) * Δ ≤ (6 / 5) * min (bfLoad I π G) (bfLoad I π F) +
      retainedBonus I π s.d0 s.f1 {g₀} S := by
    have hcd : c ≠ d := (binOpener_lt_binSecond I π S hsn).ne
    have hp := s.adjacentPair_of_classPairs hn S hsn
    have hpaid (j : Fin I.n) (hj : finalDest I π j = S) : j ∈ receipts I π S.val I.n \ {g₀} := by
      refine Finset.mem_sdiff.mpr ⟨mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val hj).symm⟩, ?_⟩
      intro hj'
      have hEq := Finset.mem_singleton.mp hj'
      exact hGS.ne (hg.symm.trans (hEq ▸ hj))
    have hsub : ({c, d} : Finset (Fin I.n)) ⊆ receipts I π S.val I.n \ {g₀} :=
      Finset.insert_subset_iff.mpr ⟨hpaid c hp.first_dest, Finset.singleton_subset_iff.mpr (hpaid d hp.second_dest)⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := bonus) hsub
      (fun j _ _ => (bonusFloor_nonneg _).trans (hfloor j))
    rw [Finset.sum_pair hcd] at hsum
    change _ ≤ retainedBonus I π s.d0 s.f1 {g₀} S at hsum
    linarith
  have hf₁bonus : bonus f₁ = 1 / 10 := by
    have hn : s.d0 ≠ some (π f₁) := fun he' => by linarith [s.d0_small _ he', hh]
    simp only [bonus, modifiedBonus, if_neg hn, if_pos hf₁]
  have hFW : bfWeight I π s.d0 s.f1 F = (6 / 5) * bfLoad I π F + 1 / 10 + bonus f₂ := by
    rw [bfWeight, hFrec, Finset.sum_pair h12, hFload]
    simp only [itemWeight]
    change (6 / 5) * I.size (π f₁) + bonus f₁ + ((6 / 5) * I.size (π f₂) + bonus f₂) = _
    rw [hf₁bonus]
    ring
  have hs := freaky_splice_local_strict Δ (bfLoad I π G) (bfLoad I π F) (bonus g₀ + bonus f₂)
    (retainedBonus I π s.d0 s.f1 {g₀} S) (by linarith only [hmax]) hmin'
  rw [hFW]
  change 21 / 10 - (12 / 5) * Δ < _ + _ + bonus g₀ + _
  linarith only [hs]

private theorem e2_weight_split (b : Fin (bins I π)) :
    bfWeight I π s.d0 s.f1 b = (6 / 5) * bfLoad I π b + retainedBonus I π s.d0 s.f1 ∅ b := by
  unfold bfWeight bfLoad retainedBonus
  rw [load_eq_sum_receipts I π _ _ le_rfl]
  simp only [Finset.sdiff_empty, itemWeight, Finset.sum_add_distrib, Finset.mul_sum]

/-- The actual dedicated/huge-first family pays the four-delta compensation
in E.2. Each other H-opener earns 0.4; the single discounted full bonus is
accounted for once, in the actual `d₀` singleton. -/
theorem e2_high_compensation {j₀ : Fin I.n} (hd₀ : s.d0 = some (π j₀)) (h17 : 17 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) + 4 * (1 / 2 - I.size (π j₀)) ≤ ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  classical
  let Δ := (1 / 2 : ℝ) - I.size (π j₀)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (s.d0_small _ hd₀)
  obtain ⟨D, j, hD, hs, hEq⟩ := s.hBins_contains_d0 hd₀
  have hj : j = j₀ := π.injective hEq
  subst j
  have hdest : finalDest I π j₀ = D := by
    have hm : j₀ ∈ receipts I π D.val I.n := by rw [hs.1]; exact Finset.mem_singleton_self _
    exact Fin.ext (mem_receipts.mp hm).2.symm
  have hbD : retainedBonus I π s.d0 s.f1 ∅ D = 2 / 5 - (3 / 5) * Δ := by
    simp only [retainedBonus, Finset.sdiff_empty, hs.1, Finset.sum_singleton, modifiedBonus, if_pos hd₀, Δ]
  have hrest (b : Fin (bins I π)) (hb : b ∈ s.hBins.erase D) :
      2 / 5 ≤ retainedBonus I π s.d0 s.f1 ∅ b := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    let i := binOpener I π b
    have hn : s.d0 ≠ some (π i) := by
      intro he
      have hj' := π.injective (Option.some.inj (hd₀.symm.trans he))
      have hde := congrArg (finalDest I π) hj'
      rw [hdest, finalDest_binOpener I π b] at hde
      exact hne hde.symm
    have hi := s.hBins_opener_isH hb
    have h i' (_ : i' ∈ receipts I π b.val I.n) : 0 ≤ modifiedBonus I.size s.d0 s.f1 (π i') :=
      (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i')).le)
    have hm := Finset.single_le_sum (f := fun i' => modifiedBonus I.size s.d0 s.f1 (π i')) h
      (binOpener_mem I π b)
    rcases hi with he | ⟨hh, hef⟩
    · exact (hn he).elim
    · change modifiedBonus I.size s.d0 s.f1 (π i) ≤ _ at hm
      rw [modifiedBonus, if_neg hn, if_neg hef, if_pos hh] at hm
      simpa only [retainedBonus, Finset.sdiff_empty] using hm
  have hbon := Finset.sum_le_sum hrest
  simp only [Finset.sum_const, nsmul_eq_mul] at hbon
  have hcount : ((s.hBins.erase D).card : ℝ) + 1 = s.hBins.card := by
    exact_mod_cast Finset.card_erase_add_one hD
  have hsum := Finset.sum_erase_add s.hBins (retainedBonus I π s.d0 s.f1 ∅) hD
  have hl := s.hBins_load_of_d0 hd₀
  change (s.hBins.card : ℝ) / 2 + ((s.hBins.card : ℝ) - 2) * Δ ≤ _ at hl
  have h17' : (17 : ℝ) ≤ s.hBins.card := by exact_mod_cast h17
  have hprod : 0 ≤ ((s.hBins.card : ℝ) - 17) * Δ := mul_nonneg (sub_nonneg.mpr h17') hΔ
  simp only [e2_weight_split, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + 4 * Δ ≤ _
  nlinarith only [hl, hprod, hΔ, hbon, hsum, hbD, hcount]

/-- E.2 Case 1 with a regular successor of `G`: the exact remaining regular
charge is the only splice input. The local charge, outside compensation,
class count and global weight identity are all calculated on actual bins. -/
theorem e2_cap_after_actual_splice (hn : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {A B F G S : Fin (bins I π)} (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) (hFG : s.FreakyCompetitor F G) (hS : S ∈ s.regularBins) (hGS : G < S)
    {j₀ g₀ : Fin I.n} (hd₀ : s.d0 = some (π j₀)) (hg : finalDest I π g₀ = G)
    (hR : 1 < bfLoad I π F + I.size (π g₀))
    (hGF : 1 + I.size (π j₀) < bfLoad I π F + bfLoad I π G)
    (h17 : 17 ≤ s.hBins.card)
    (hRemain : (s.regularBins.card : ℝ) - 6 / 5 ≤
      (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) - modifiedBonus I.size s.d0 s.f1 (π g₀) -
        (6 / 5) * bfLoad I π G - retainedBonus I π s.d0 s.f1 {g₀} S) :
    bins I π ≤ (17 * opt I) / 10 := by
  let Δ := (1 / 2 : ℝ) - I.size (π j₀)
  let remain := (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) - modifiedBonus I.size s.d0 s.f1 (π g₀) -
    (6 / 5) * bfLoad I π G - retainedBonus I π s.d0 s.f1 {g₀} S
  let splice := (6 / 5) * bfLoad I π G + retainedBonus I π s.d0 s.f1 {g₀} S +
    modifiedBonus I.size s.d0 s.f1 (π g₀) + bfWeight I π s.d0 s.f1 F
  have hf := s.freakyBins_eq_singleton ((s.mem_freakyBins F).mpr ⟨G, hFG⟩)
  have hCount := s.classBins_card
  rw [← s.regular_freaky_card, hf, Finset.card_singleton] at hCount
  have hW := s.classBins_sum_weight
  rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint, hf, Finset.sum_singleton] at hW
  have hloc := s.e2_local_charge hn hv ha hb hab hbf hFG hS hGS hd₀ hg hR hGF
  change 21 / 10 - (12 / 5) * Δ < splice at hloc
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (s.d0_small _ hd₀)
  exact cap_of_freaky_after_charges (bins I π) (opt I) s.regularBins.card s.bigBins.card s.hBins.card
    Δ remain splice (∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b) (∑ b ∈ s.bigBins, bfWeight I π s.d0 s.f1 b)
    (∑ b : Fin (bins I π), bfWeight I π s.d0 s.f1 b) (by omega) hRemain (by linarith)
    (s.e2_high_compensation hd₀ h17) s.bigBins_weight (by dsimp [remain, splice]; linarith) s.bins_weight_le_opt

end BFAbsolute.DosaSgall.ClassSelection
