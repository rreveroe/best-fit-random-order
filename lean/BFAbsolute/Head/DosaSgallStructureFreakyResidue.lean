import BFAbsolute.Head.DosaSgallStructureE2
import BFAbsolute.Head.DosaSgallClassCountsActual
import BFAbsolute.Head.DosaSgallStructureD3
import BFAbsolute.Head.DosaSgallStructureLowOpt
import BFAbsolute.Head.DosaSgallStructureCase2

/-! Actual residue splices for a late freaky bin. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem fr_edge_pay {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (d₀ f₁ : Option (Label I)) (i : Fin n)
    (hl : 2 / 3 ≤ bfLoad I π (C i.castSucc)) : 1 ≤ d2EdgeCharge (π := π) C E d₀ f₁ i := by
  obtain ⟨c, d, he⟩ := h.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
  obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
  have unpack (j : Fin I.n) (hj : j ∈ d1Medium I π (C i.succ) \ E) :
      j ∈ receipts I π (C i.succ).val I.n \ E :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
  exact charge_successor I π d₀ f₁ E (C i.castSucc) (C i.succ) hl
    ⟨u, v, huv, unpack u hu, unpack v hv, (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩

/-- Proposition 4.11(iii) in the all-large case, written for the exact
indexed edge that is omitted. An edge omission never drops the first bonus
or the terminal scaled load. -/
theorem fr_all_large_omit_edge {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (d₀ f₁ : Option (Label I)) (g : Fin n)
    (hl : ∀ i, 2 / 3 ≤ bfLoad I π (C i)) :
    (n + 1 : ℝ) - 6 / 5 ≤ d2RegularWeight (π := π) C E d₀ f₁ - d2EdgeCharge (π := π) C E d₀ f₁ g := by
  classical
  let S : Finset (Fin n) := Finset.univ.erase g
  have hs : (S.card : ℝ) ≤ ∑ i ∈ S, d2EdgeCharge (π := π) C E d₀ f₁ i := by
    simpa using Finset.sum_le_sum (s := S) (fun i _ => fr_edge_pay h d₀ f₁ i (hl _))
  have hC : S.card + 1 = n := by simpa [S] using Finset.card_erase_add_one (Finset.mem_univ g)
  have hCR : (S.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hC
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (d2EdgeCharge (π := π) C E d₀ f₁) (Finset.mem_univ g)
  change (∑ i ∈ S, d2EdgeCharge (π := π) C E d₀ f₁ i) + d2EdgeCharge (π := π) C E d₀ f₁ g = _ at he
  have hb : 0 ≤ retainedBonus I π d₀ f₁ E (C 0) :=
    Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [d2_regular_weight_eq]
  linarith [hl (Fin.last n)]

/-- At the residual count, the late-freaky competitor cannot be terminal
when that terminal has rank two. Density supplies a distinct earlier
common bin if the competitor is a putative terminal. Its first two items
and `g₀` are then three actual non-small receipts. -/
theorem fr_G_nonterminal {n : ℕ} (hc : s.regularBins.card = n + 1) (hn : 0 < n)
    (hp : s.AdjacentClassPairs) {F : Fin (bins I π)} {i : Fin (n + 1)}
    (hFG : s.FreakyCompetitor F (s.regularChain hc i))
    (hRank : (d1Medium I π (s.regularChain hc (Fin.last n))).card ≤ 2)
    {hF : (receipts I π F.val I.n).card ≠ 1} {g₀ : Fin I.n}
    (ht : binSecond I π F hF < g₀) (hg : finalDest I π g₀ = s.regularChain hc i)
    (hr : 1 < bfLoad I π F + I.size (π g₀)) : i ≠ Fin.last n := by
  intro hi
  subst i
  have h0 : (0 : Fin (n + 1)) < Fin.last n := hn
  have hA := s.regularBins_subset_common (s.regularChain_mem hc 0)
  have hAG := (s.regularChain hc).strictMono h0
  have h3 := s.e2_G_rank_ge_three hp hFG hA hAG ht hg hr
  omega

private theorem fr_residue_bad (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10) :
    ¬ bins I π ≤ (17 * opt I) / 10 := by
  intro h
  have hn : 10 * bins I π ≤ 17 * opt I := by omega
  have hr : 10 * (bins I π : ℝ) ≤ 17 * (opt I : ℝ) := by exact_mod_cast hn
  linarith

/-- In the terminal-light residual with OPT at least seventeen, D.2 reaches
alpha eight. At OPT seventeen a failure gives five actual rank-four bins;
the actual regular/big cover has at least eleven bins and the D.3 volume
contradiction applies. This works also with two reserved positions. -/
theorem fr_residue_terminal_alpha {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    {E : Finset (Fin I.n)} (hE : E.card ≤ 2)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (mark : Option (Fin (n + 1) × Fin I.n))
    (hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3) :
    8 ≤ d2Alpha (π := π) (s.regularChain hc).toEmbedding E mark := by
  have hbad := fr_residue_bad hres
  have hρ := s.regular_count_actual hN (by omega) hbad 1 (by norm_num) (by linarith)
  rw [hc, Nat.cast_add, Nat.cast_one] at hρ
  have hcases : opt I = 17 ∨ 27 ≤ opt I := by omega
  rcases hcases with hk17 | hk27
  · by_contra! hα
    have hkR : (opt I : ℝ) = 17 := by exact_mod_cast hk17
    have hρR : (9 : ℝ) < (n : ℝ) + 1 := by linarith
    have hρN : 10 ≤ n + 1 := by
      have hh : 9 < n + 1 := by exact_mod_cast hρR
      omega
    have hcount := d2_eligible_count ht mark hE
    have h6 : 6 ≤ (d2Rank23 (π := π) (s.regularChain hc).toEmbedding E mark).card +
        (d2Rank4 (π := π) (s.regularChain hc).toEmbedding E mark).card := by omega
    have h5 := d2_low_alpha_many_rank_four _ _ mark h6 hα
    have hclose : (bins I π : ℝ) = 29 := by linarith
    have hB : bins I π = 29 := by exact_mod_cast hclose
    let V := s.regularBins ∪ s.bigBins
    have hdis : Disjoint s.regularBins s.bigBins :=
      (s.classBins_disjoint (c := .common) (d := .big) (by decide)).mono_left s.regularBins_subset_common
    have hcard : 11 ≤ V.card := by
      have hh := s.hBins_card_le_opt
      have hcc := s.classified_card
      rw [← s.hBins_card, s.freakyBins_eq_singleton hF, Finset.card_singleton] at hcc
      rw [show V = _ by rfl, Finset.card_union_of_disjoint hdis]
      omega
    let L := s.regularChain hc (Fin.last n)
    let x := ((2 / 3 : ℝ) - bfLoad I π L) / 2
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hload : bfLoad I π L = 2 / 3 - 2 * x := by dsimp [x]; ring
    have hhalf := s.common_load_gt_half_of_violation hN (by omega)
      (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))
    exact d3_no_special_opt_of_ranks ht mark V
      (fun i => Finset.mem_union_left _ (s.regularChain_mem hc i))
      (fun b hb => (Finset.mem_union.mp hb).imp (fun hh => s.regularChain_index hc hh)
        (fun hh => ((s.mem_bigBins b).mp hh).2.2)) hx hhalf.le hload (Or.inr ⟨hk17, hB.ge, h5, hcard⟩)
  · have hkR : (27 : ℝ) ≤ opt I := by exact_mod_cast hk27
    have hρR : (11 : ℝ) < (n : ℝ) + 1 := by linarith
    have hρN : 12 ≤ n + 1 := by
      have hh : 11 < n + 1 := by exact_mod_cast hρR
      omega
    exact (d2_alpha_count ht mark hE).2.1 hρN

/-- The exact remaining regular weight in E.2 comes from the all-large,
internal-light or terminal-light branch of Appendix D. -/
theorem fr_residue_remaining {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) {g₀ : Fin I.n} (g : Fin n)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding {g₀}) :
    (n + 1 : ℝ) - 6 / 5 ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding {g₀} s.d0 s.f1 -
        d2EdgeCharge (π := π) (s.regularChain hc).toEmbedding {g₀} s.d0 s.f1 g := by
  by_cases hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
  · let x := ((2 / 3 : ℝ) - bfLoad I π (s.regularChain hc (Fin.last n))) / 2
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hload : bfLoad I π (s.regularChain hc (Fin.last n)) = 2 / 3 - 2 * x := by dsimp [x]; ring
    have hhalf := s.common_load_gt_half_of_violation hN (by have := fr_residue_bad hres; omega)
      (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))
    exact d2_freaky_splice ht g s.d0 s.f1 hx hhalf.le hload
      (s.fr_residue_terminal_alpha hc hN hk hmod hres hF (by simp) ht (some (g.castSucc, g₀)) hl)
  · by_cases hi : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
    · obtain ⟨k, hk'⟩ := hi
      let x := (2 / 3 : ℝ) - bfLoad I π (s.regularChain hc k.castSucc)
      have hx : 0 < x := sub_pos.mpr hk'
      have hload : bfLoad I π (s.regularChain hc k.castSucc) = 2 / 3 - x := by dsimp [x]; ring
      have hh := case2_omit_edge ht k g s.d0 s.f1 hx hload
      linarith only [hh, hx]
    · apply fr_all_large_omit_edge ht s.d0 s.f1 g
      intro i
      by_cases he : i = Fin.last n
      · simpa only [he] using le_of_not_gt hl
      · let k : Fin n := ⟨i.val, by have hh := i.isLt; have hn : i.val ≠ n := fun h => he (Fin.ext h); omega⟩
        have hki : k.castSucc = i := Fin.ext rfl
        exact le_of_not_gt (fun h => hi ⟨k, by simpa only [hki] using h⟩)

private theorem fr_regular_signed {n : ℕ} (hc : s.regularBins.card = n + 1)
    (E : Finset (Fin I.n)) (hE : ∀ j ∈ E, finalDest I π j ∈ s.regularBins) :
    d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 =
      (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) -
        ∑ j ∈ E, modifiedBonus I.size s.d0 s.f1 (π j) := by
  rw [d2_weight_eq_sub_reserved (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1
    (fun j hj => by obtain ⟨i, hi⟩ := s.regularChain_index hc (hE j hj); exact ⟨i, hi.symm⟩)]
  rw [← s.regularChain_map_univ hc, Finset.sum_map]

/-- Late-freaky residue closes on the actual selected classes. The terminal
rank-two audit and H-family saturation are explicit residual hypotheses;
no reservation or regular-edge charge is assumed. -/
theorem fr_cap_late_freaky_of_residue {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    (hHigh : 17 ≤ s.hBins.card)
    {A B F : Fin (bins I π)} (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) (hF : F ∈ s.freakyBins)
    (hRank : (d1Medium I π (s.regularChain hc (Fin.last n))).card ≤ 2) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hρ := s.regular_count_actual hN (by omega) (fr_residue_bad hres) 1 (by norm_num) (by linarith)
  rw [hc, Nat.cast_add, Nat.cast_one] at hρ
  have hkR : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
  have hn : 0 < n := by
    have h : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨i, j₀, g₀, hFG, hd₀, hg₀, ⟨hFn, ht⟩, _, hR, hGF, htrace⟩ := s.exists_d2_freaky_data hN hc hF
  have hne := s.fr_G_nonterminal hc hn hN.classPairs hFG hRank ht hg₀ hR
  let g : Fin n := ⟨i.val, by have hh := i.isLt; have hn' : i.val ≠ n := fun h => hne (Fin.ext h); omega⟩
  have hgi : g.castSucc = i := Fin.ext rfl
  have hGS : s.regularChain hc i < s.regularChain hc g.succ :=
    (s.regularChain hc).strictMono (by rw [← hgi]; change g.val < g.val + 1; omega)
  have hremaining := s.fr_residue_remaining hc hN hk hmod hres hF g htrace
  have hE : ∀ j ∈ ({g₀} : Finset (Fin I.n)), finalDest I π j ∈ s.regularBins := by
    intro j hj
    rw [Finset.mem_singleton.mp hj, hg₀]
    exact s.regularChain_mem hc i
  rw [s.fr_regular_signed hc {g₀} hE, Finset.sum_singleton, d2EdgeCharge] at hremaining
  change _ ≤ _ - ((6 / 5) * bfLoad I π (s.regularChain hc g.castSucc) +
    retainedBonus I π s.d0 s.f1 {g₀} (s.regularChain hc g.succ)) at hremaining
  rw [hgi] at hremaining
  apply s.e2_cap_after_actual_splice hN.classPairs hN.laterRefusal ha hb hab hbf hFG
    (s.regularChain_mem hc g.succ) hGS hd₀ hg₀ hR hGF hHigh
  rw [hc, Nat.cast_add, Nat.cast_one]
  linarith

private theorem fr_all_large_retained {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (d₀ f₁ : Option (Label I))
    (hl : ∀ i, 2 / 3 ≤ bfLoad I π (C i)) :
    (n + 1 : ℝ) - 1 / 5 ≤ d2RegularWeight (π := π) C E d₀ f₁ := by
  have hs : (n : ℝ) ≤ ∑ i : Fin n, d2EdgeCharge (π := π) C E d₀ f₁ i := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => fr_edge_pay ht d₀ f₁ i (hl _))
  have hb : 0 ≤ retainedBonus I π d₀ f₁ E (C 0) :=
    Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [d2_regular_weight_eq]
  linarith [hl (Fin.last n)]

/-- Ordinary retained deficit for a freaky residual with up to two actual
reserved items, in all three regular-chain size cases. -/
theorem fr_residue_retained {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) {E : Finset (Fin I.n)} (hE : E.card ≤ 2)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (mark : Option (Fin (n + 1) × Fin I.n)) :
    (n + 1 : ℝ) - 1 / 5 ≤ d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
  by_cases hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
  · let x := ((2 / 3 : ℝ) - bfLoad I π (s.regularChain hc (Fin.last n))) / 2
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hload : bfLoad I π (s.regularChain hc (Fin.last n)) = 2 / 3 - 2 * x := by dsimp [x]; ring
    have hhalf := s.common_load_gt_half_of_violation hN (by have := fr_residue_bad hres; omega)
      (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))
    exact (d2_actual_thresholds ht mark s.d0 s.f1 hx hhalf.le hload).2
      (s.fr_residue_terminal_alpha hc hN hk hmod hres hF hE ht mark hl)
  · by_cases hi : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
    · obtain ⟨k, hk'⟩ := hi
      let x := (2 / 3 : ℝ) - bfLoad I π (s.regularChain hc k.castSucc)
      have hx : 0 < x := sub_pos.mpr hk'
      have hload : bfLoad I π (s.regularChain hc k.castSucc) = 2 / 3 - x := by dsimp [x]; ring
      have hh := case2_regular_weight ht k s.d0 s.f1 hx hload
      linarith only [hh, hx]
    · apply fr_all_large_retained ht s.d0 s.f1
      intro i
      by_cases he : i = Fin.last n
      · simpa only [he] using le_of_not_gt hl
      · let k : Fin n := ⟨i.val, by have hh := i.isLt; have hn' : i.val ≠ n := fun h => he (Fin.ext h); omega⟩
        have hki : k.castSucc = i := Fin.ext rfl
        exact le_of_not_gt (fun h => hi ⟨k, by simpa only [hki] using h⟩)

/-- The later rank-three case forces `F` large: otherwise three medium
receipts in that later regular bin would each exceed a third, by the
actual refusals in `F`. -/
theorem fr_earlier_F_large_of_rank_three (hp : s.AdjacentClassPairs)
    {F S : Fin (bins I π)} (hF : F ∈ s.commonBins) (hS : S ∈ s.regularBins) (hFS : F < S)
    (hRank : 3 ≤ (d1Medium I π S).card) : 2 / 3 ≤ bfLoad I π F := by
  classical
  by_contra! hFl
  obtain ⟨c, d, he⟩ := s.d1Edge_of_common_regular hp hF hS hFS
  have hM (j : Fin I.n) (hj : j ∈ d1Medium I π S) : (1 / 3 : ℝ) ≤ I.size (π j) :=
    by linarith [(d1_medium_refusal he hj).2]
  have hsum := Finset.sum_le_sum hM
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hload : (∑ j ∈ d1Medium I π S, I.size (π j)) ≤ bfLoad I π S := by
    rw [bfLoad, load_eq_sum_receipts I π _ _ le_rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (I.size_pos (π j)).le)
  have hcount : (3 : ℝ) ≤ (d1Medium I π S).card := by exact_mod_cast hRank
  linarith [he.right_common]

private theorem fr_two_reservations {n : ℕ} (hc : s.regularBins.card = n + 1)
    {k : Fin n} {c g₀ : Fin I.n} (hcD : finalDest I π c = s.regularChain hc k.succ)
    (hgD : finalDest I π g₀ ≠ s.regularChain hc k.succ)
    (hRank : 3 ≤ (d1Medium I π (s.regularChain hc k.succ)).card)
    (ht : D2Trace I π (s.regularChain hc).toEmbedding {g₀}) :
    D2Trace I π (s.regularChain hc).toEmbedding {g₀, c} := by
  classical
  refine ⟨ht.ordered_edges, ?_⟩
  intro i
  by_cases hi : i = k
  · subst i
    let M := d1Medium I π (s.regularChain hc k.succ)
    have hsize : 2 ≤ (M.erase c).card := by
      by_cases hm : c ∈ M
      · have h := Finset.card_erase_add_one hm
        change 3 ≤ M.card at hRank
        omega
      · rw [Finset.erase_eq_of_notMem hm]; exact le_trans (by decide) hRank
    obtain ⟨Q, hQ, hcard⟩ := Finset.exists_subset_card_eq hsize
    obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp hcard
    have hpaid (j : Fin I.n) (hj : j ∈ Q) : j ∈ M \ {g₀, c} := by
      obtain ⟨hjc, hjm⟩ := Finset.mem_erase.mp (hQ hj)
      have hjg : j ≠ g₀ := by
        intro heq
        exact hgD (heq ▸ Fin.ext (mem_receipts.mp (Finset.mem_filter.mp hjm).1).2.symm)
      exact Finset.mem_sdiff.mpr ⟨hjm, by simp [hjg, hjc]⟩
    exact ⟨u, v, huv, hpaid u (by simp [he]), hpaid v (by simp [he])⟩
  · obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
    have hp (j : Fin I.n) (hj : j ∈ d1Medium I π (s.regularChain hc i.succ) \ {g₀}) :
        j ∈ d1Medium I π (s.regularChain hc i.succ) \ {g₀, c} := by
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hj
      have hjg : j ≠ g₀ := by simpa using hn
      have hjc : j ≠ c := by
        intro he
        have hdest : finalDest I π j = s.regularChain hc i.succ :=
          Fin.ext (mem_receipts.mp (Finset.mem_filter.mp hm).1).2.symm
        have hh := (s.regularChain hc).injective (hdest.symm.trans (he ▸ hcD))
        have hv' := congrArg (fun i : Fin (n + 1) => i.val) hh
        exact hi (Fin.ext (by change i.val + 1 = k.val + 1 at hv'; omega))
      exact Finset.mem_sdiff.mpr ⟨hm, by simp [hjg, hjc]⟩
    exact ⟨u, v, huv, hp u hu, hp v hv⟩

/-- Freaky Case 2 from the main theorem: a rank-at-least-three regular bin
opens after `F`. Its actual medium item is reserved with `g₀`; two paid
receipts survive at every successor. This closes the residue without an
extra postulated refusal or a remaining regular charge. -/
theorem fr_cap_early_rank_three_of_residue {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * opt I + 1 / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (k : Fin n)
    (hFS : F < s.regularChain hc k.succ) (hRank : 3 ≤ (d1Medium I π (s.regularChain hc k.succ)).card) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  let S := s.regularChain hc k.succ
  obtain ⟨i, j₀, g₀, hFG, hd₀, hg₀, _, _, hR, _, htrace⟩ := s.exists_d2_freaky_data hN hc hF
  have hgS : finalDest I π g₀ ≠ S := fun he =>
    ((hFG.2.2.2.1.trans hFS).ne) (hg₀.symm.trans he)
  have hRankS : 3 ≤ (d1Medium I π S).card := hRank
  obtain ⟨c, hcM⟩ := Finset.card_pos.mp (by omega : 0 < (d1Medium I π S).card)
  have hcS : finalDest I π c = S := Fin.ext (mem_receipts.mp (Finset.mem_filter.mp hcM).1).2.symm
  have hgc : g₀ ≠ c := fun he => hgS (he.symm ▸ hcS)
  have htwo := s.fr_two_reservations hc hcS hgS hRank htrace
  have hcount : ({g₀, c} : Finset (Fin I.n)).card ≤ 2 := by rw [Finset.card_pair hgc]
  have hret := s.fr_residue_retained hc hN hk hmod hres hF hcount htwo (some (i, g₀))
  have hE : ∀ j ∈ ({g₀, c} : Finset (Fin I.n)), finalDest I π j ∈ s.regularBins := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hg₀]; exact s.regularChain_mem hc i
    · rw [hcS]; exact s.regularChain_mem hc k.succ
  rw [s.fr_regular_signed hc {g₀, c} hE, Finset.sum_pair hgc] at hret
  have hFl := s.fr_earlier_F_large_of_rank_three hN.classPairs (s.freakyBins_subset_common hF)
    (s.regularChain_mem hc k.succ) hFS hRank
  obtain ⟨u, v, he⟩ := s.d1Edge_of_common_regular hN.classPairs (s.freakyBins_subset_common hF)
    (s.regularChain_mem hc k.succ) hFS
  have hRc : 1 < bfLoad I π F + I.size (π c) := by linarith [(d1_medium_refusal he hcM).2]
  have ha := amortize_two (bfLoad I π F) (I.size (π g₀)) (I.size (π c))
    (modifiedBonus I.size s.d0 s.f1 (π g₀)) (modifiedBonus I.size s.d0 s.f1 (π c)) hFl hR hRc
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π g₀)).le)
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π c)).le)
  let f₁ := binOpener I π F
  have hf₁ : s.f1 = some (π f₁) := (s.specialBin_eq_some_iff F).mp hFG.1
  have hd : s.d0 ≠ some (π f₁) := fun h => by linarith [s.d0_small _ h, s.f1_huge _ hf₁]
  have hb₁ : modifiedBonus I.size s.d0 s.f1 (π f₁) = 1 / 10 := by
    simp only [modifiedBonus, if_neg hd, if_pos hf₁]
  have hFweight : (6 / 5) * bfLoad I π F + 1 / 10 ≤ bfWeight I π s.d0 s.f1 F := by
    have hsum := Finset.single_le_sum (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
      (fun j _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
      (binOpener_mem I π F)
    change modifiedBonus I.size s.d0 s.f1 (π f₁) ≤ _ at hsum
    rw [hb₁] at hsum
    simp only [bfLoad, bfWeight, itemWeight, load_eq_sum_receipts I π _ _ le_rfl, Finset.sum_add_distrib,
      Finset.mul_sum]
    exact add_le_add_left hsum _
  have hH := s.hBins_weight_of_d0 hd₀ (by have := s.five_hBins_of_violation (by omega) (fr_residue_bad hres); omega)
  have hf := s.freakyBins_eq_singleton hF
  have hCount := s.classBins_card
  rw [← s.regular_freaky_card, hf, Finset.card_singleton] at hCount
  have hCountR : (s.hBins.card : ℝ) + s.bigBins.card + ((n : ℝ) + 1) + 1 = (bins I π : ℝ) := by
    exact_mod_cast (show s.hBins.card + s.bigBins.card + (n + 1) + 1 = bins I π by omega)
  have hW := s.classBins_sum_weight
  rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint, hf, Finset.sum_singleton] at hW
  apply cap_of_strict_weight (bins I π) (opt I) _ _ s.bins_weight_le_opt
  linarith [s.bigBins_weight]

end BFAbsolute.DosaSgall.ClassSelection
