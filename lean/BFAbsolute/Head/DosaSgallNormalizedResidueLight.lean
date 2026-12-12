import BFAbsolute.Head.DosaSgallNormalizedResidue
import BFAbsolute.Head.DosaSgallStructureRegularTerminal
import BFAbsolute.Head.DosaSgallOpeningPairActual

/-! Appendix E.1: the boosted edge in the light-internal and light-terminal
regular branches. In the terminal case its ordinary D.1 credit is removed
before assigning the extra tenth; the actual opening pair supplies the
predecessor offset. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem residue_cap_of_regular_tenth {n : ℕ} (hc : s.regularBins.card = n + 1)
    (_hN : s.NormalizedClassTrace) (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hF : s.freakyBins = ∅)
    (hpay : (n + 1 : ℝ) - 1 / 10 ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding ∅ s.d0 s.f1) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hH := s.five_hBins_of_violation hk hbad
  have hcr : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
  rw [s.regularChain_weight_eq_sub_reserved hc ∅ (by simp), Finset.sum_empty, sub_zero] at hpay
  exact s.cap_of_common_tenth (by omega) (by simpa [hcr, hc, Nat.cast_add] using hpay)

/-- A boosted edge is different from the outgoing edge of a light internal
bin. The latter edge still pays its Case 2 correction, while the terminal
load absorbs that correction and the marked edge pays the strict tenth. -/
theorem no_late_nonsmall_after_regular_successor_light_internal {n : ℕ}
    (hc : s.regularBins.card = n + 1) (hN : s.NormalizedClassTrace)
    (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅)
    (k : Fin n) (hl : bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3)
    (i : Fin n) {j : Fin I.n} (hlate : binOpener I π (s.regularChain hc i.succ) < j)
    (hd : finalDest I π j = s.regularChain hc i.castSucc) : I.size (π j) ≤ 1 / 6 := by
  classical
  by_contra! hj
  let C := (s.regularChain hc).toEmbedding
  let w := d2EdgeCharge (π := π) C ∅ s.d0 s.f1
  let x := (2 / 3 : ℝ) - bfLoad I π (C k.castSucc)
  have hx : 0 < x := sub_pos.mpr hl
  have hx' : bfLoad I π (C k.castSucc) = 2 / 3 - x := by dsimp [x]; ring
  have ht := s.d2Trace_empty hN.classPairs hc
  have hboost : (11 / 10 : ℝ) < w i :=
    s.late_nonsmall_boosts_regular_edge hN
      (s.regularBins_subset_common (s.regularChain_mem hc i.castSucc)) (s.regularChain_mem hc i.succ)
      ((s.regularChain hc).strictMono (by change i.val < i.val + 1; omega)) hlate hd hj ∅ (by simp)
  have hik : i ≠ k := by
    intro he
    subst i
    -- The boosted receipt separately forces its predecessor above 3/4.
    have hpre := s.late_nonsmall_regular_predecessor_gt_three_quarters hN
      (s.regularBins_subset_common (s.regularChain_mem hc k.castSucc)) (s.regularChain_mem hc k.succ)
      ((s.regularChain hc).strictMono (by change k.val < k.val + 1; omega)) hlate hd hj
    linarith only [hl, hpre]
  have hpay (m : Fin n) : 1 + (if m = i then (1 / 10 : ℝ) else 0) ≤
      w m + if m = k then (6 / 5 : ℝ) * x else 0 := by
    by_cases hmi : m = i
    · subst m
      rw [if_pos rfl, if_neg hik, add_zero]
      linarith only [hboost]
    rw [if_neg hmi, add_zero]
    by_cases hmk : m = k
    · subst m
      have hb := case2_later_paid_bonus ht k k (by change k.val < k.val + 1; omega) s.d0 s.f1 hx hx'
      simp only [w, d2EdgeCharge, if_true, hx']
      linarith only [hb]
    · have hne : m.castSucc ≠ k.castSucc := fun e => hmk (Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) e))
      have hpred : 2 / 3 ≤ bfLoad I π (C m.castSucc) := by
        rcases lt_or_gt_of_ne hne with hb | ha
        · obtain ⟨c, d, he⟩ := ht.ordered_edges _ _ hb
          have hh := d1_prior_load_from_light he (x := x / 2) (by linarith only [hx'])
          linarith only [hh, hx]
        · linarith only [(case2_later_geometry ht k ha hx hx').1, hx]
      simpa [hmk, w] using s.residue_edge_unit hc hN m hpred
  have hsum : (n : ℝ) + 1 / 10 ≤ (∑ m : Fin n, w m) + (6 / 5) * x := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun m _ => hpay m)
  have hlast := (case2_later_geometry ht k (show k.castSucc < Fin.last n from k.isLt) hx hx').1
  have hfirst : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (C 0) := Finset.sum_nonneg fun j _ =>
    (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  have he := d2_regular_weight_eq (π := π) C ∅ s.d0 s.f1
  change _ = _ + (∑ m : Fin n, w m) + _ at he
  exact hbad (s.residue_cap_of_regular_tenth hc hN hk hbad hF (by linarith only [he, hsum, hlast, hfirst, hx]))

private theorem residue_alpha_erase_terminal_light {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10)
    (hLight : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3) (i : Fin n) :
    8 ≤ 2 * ((d2Rank23 (π := π) (s.regularChain hc).toEmbedding ∅ none).erase i).card +
      ((d2Rank4 (π := π) (s.regularChain hc).toEmbedding ∅ none).erase i).card := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let A := d2Rank23 (π := π) C ∅ none
  let B := d2Rank4 (π := π) C ∅ none
  have hcount := s.regular_count_actual hN (by omega) hbad 1 (by norm_num) (by linarith)
  rw [hc, Nat.cast_add, Nat.cast_one] at hcount
  have hn : 9 ≤ n := by
    have hk' : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
    by_contra! hn'
    have hne : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
    linarith only [hk', hne, hcount]
  let lastEdge : Fin n := ⟨n - 1, by omega⟩
  let S := ((Finset.univ : Finset (Fin n)).erase i).erase lastEdge
  have hS : n - 2 ≤ S.card := by
    change n - 2 ≤ (((Finset.univ : Finset (Fin n)).erase i).erase lastEdge).card
    have hm := Finset.card_erase_of_mem (Finset.mem_univ i)
    by_cases he : lastEdge ∈ (Finset.univ : Finset (Fin n)).erase i
    · have hh := Finset.card_erase_of_mem he
      rw [hh, hm, Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.erase_eq_of_notMem he, hm, Finset.card_univ, Fintype.card_fin]
      omega
  have ht := s.d2Trace_empty hN.classPairs hc
  have hsub : S ⊆ A.erase i ∪ B.erase i := by
    intro j hj
    obtain ⟨hlast, hj⟩ := Finset.mem_erase.mp hj
    have hji := (Finset.mem_erase.mp hj).1
    have hlast' : j.succ ≠ Fin.last n := by
      intro he
      apply hlast
      exact Fin.ext (by have hh := congrArg Fin.val he; change j.val + 1 = n at hh; change j.val = n - 1; omega)
    have hel : d2Eligible (π := π) C ∅ none j := ⟨hlast', by simp, by simp [d2FreakyGap]⟩
    obtain ⟨c, d, hE⟩ := ht.ordered_edges j.castSucc j.succ (by change j.val < j.val + 1; omega)
    change D1Edge I π (C j.castSucc) (C j.succ) c d at hE
    rcases d1_rank_cases hE with h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, by simp [A, d2Rank23, hel, h2]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, by simp [A, d2Rank23, hel, h3]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hji, by simp [B, d2Rank4, hel, h4]⟩)
  have hsum : n - 2 ≤ (A.erase i).card + (B.erase i).card :=
    hS.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  change 8 ≤ 2 * (A.erase i).card + (B.erase i).card
  by_contra! hα
  have hn9 : n = 9 := by omega
  have h17 : opt I = 17 := by
    have hu : (opt I : ℝ) < 19 := by rw [hn9] at hcount; linarith
    have hu' : opt I < 19 := by exact_mod_cast hu
    omega
  have hB : 5 ≤ B.card := by have hh := Finset.card_erase_le (s := B) (a := i); omega
  have hBins : 29 ≤ bins I π := by
    have h17' : (opt I : ℝ) = 17 := by exact_mod_cast h17
    exact_mod_cast (show (29 : ℝ) ≤ bins I π by linarith)
  let V := s.regularBins ∪ s.bigBins
  have hVcard : 11 ≤ V.card := by
    have hcr : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
    have hC := s.classBins_card
    rw [hcr] at hC
    have hdis : Disjoint s.regularBins s.bigBins :=
      (s.classBins_disjoint (c := .common) (d := .big) (by decide)).mono_left s.regularBins_subset_common
    rw [show V = _ from rfl, Finset.card_union_of_disjoint hdis]
    have hH := s.hBins_card_le_opt
    omega
  let y := ((2 / 3 : ℝ) - bfLoad I π (C (Fin.last n))) / 2
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hLight.le) (by norm_num)
  have hterm : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * y := by dsimp [y]; ring
  have hhalf := (s.common_load_gt_half_of_violation hN (by omega)
    (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))).le
  have hCV (j : Fin (n + 1)) : C j ∈ V := Finset.mem_union_left _ (s.regularChain_mem hc j)
  have hV (b) (hb : b ∈ V) : (∃ j, C j = b) ∨ 5 / 6 ≤ bfLoad I π b :=
    (Finset.mem_union.mp hb).imp (fun h => s.regularChain_index hc h)
      (fun h => ((s.mem_bigBins b).mp h).2.2)
  exact d3_no_special_opt_of_ranks ht none V hCV hV hy hhalf hterm (Or.inr ⟨h17, hBins, hB, hVcard⟩)

/-- Light-terminal branch of E.1. The scaled terminal charge uses its
opening-pair mass. All unmarked eligible edges still pay their D.1 offsets:
there are at least eight weighted units after erasing the marked edge. -/
theorem no_late_nonsmall_after_regular_successor_light_terminal {n : ℕ}
    (hc : s.regularBins.card = n + 1) (hN : s.NormalizedClassTrace)
    (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hF : s.freakyBins = ∅) (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10)
    (hLight : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3)
    (i : Fin n) {j : Fin I.n} (hlate : binOpener I π (s.regularChain hc i.succ) < j)
    (hd : finalDest I π j = s.regularChain hc i.castSucc) : I.size (π j) ≤ 1 / 6 := by
  classical
  by_contra! hj
  let C := (s.regularChain hc).toEmbedding
  let L := C (Fin.last n)
  change bfLoad I π L < 2 / 3 at hLight
  let w := d2EdgeCharge (π := π) C ∅ s.d0 s.f1
  let w' (m : Fin n) := w m - if m = i then (1 / 10 : ℝ) else 0
  let A := (d2Rank23 (π := π) C ∅ none).erase i
  let B := (d2Rank4 (π := π) C ∅ none).erase i
  have halpha : (8 : ℝ) ≤ 2 * (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast s.residue_alpha_erase_terminal_light hc hN hk hmod hbad hF hres hLight i
  have hLreg : L ∈ s.regularBins := s.regularChain_mem hc (Fin.last n)
  have hLn := ((s.mem_commonBins L).mp (s.regularBins_subset_common hLreg)).1
  let p := terminalPairMass L hLn
  have hpsize : p ≤ bfLoad I π L := by
    have hsub : {binOpener I π L, binSecond I π L hLn} ⊆ receipts I π L.val I.n :=
      Finset.insert_subset_iff.mpr ⟨binOpener_mem I π L,
        Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (binSecond_mem_erase I π L hLn))⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub
      (fun j _ _ => (I.size_pos _).le)
    rwa [Finset.sum_pair (binOpener_lt_binSecond I π L hLn).ne,
      ← load_eq_sum_receipts I π L.val I.n le_rfl] at hsum
  let x := ((2 / 3 : ℝ) - p) / 2
  have hpHalf := s.rtr_terminal_pair_gt_half hc hN.classPairs hk hres hF hLn
  have hx : 0 ≤ x := by dsimp [x]; linarith only [hpsize, hLight]
  have hx' : x ≤ 1 / 12 := by dsimp [x, p, L, C]; linarith only [hpHalf]
  have hp : p = 2 / 3 - 2 * x := by dsimp only [x]; ring
  have ht := s.d2Trace_empty hN.classPairs hc
  have hPrior (l : Fin (n + 1)) (hl : l ≠ Fin.last n) : 2 / 3 + x ≤ bfLoad I π (C l) := by
    have hl' : l < Fin.last n := by
      change l.val < n
      have hn : l.val ≠ n := fun e => hl (Fin.ext e)
      have := l.isLt
      omega
    exact (s.load_before_light_pair hN (s.regularBins_subset_common (s.regularChain_mem hc l)) hLreg
      ((s.regularChain hc).strictMono hl') hLn hp).le
  have hboost : (11 / 10 : ℝ) < w i :=
    s.late_nonsmall_boosts_regular_edge hN
      (s.regularBins_subset_common (s.regularChain_mem hc i.castSucc)) (s.regularChain_mem hc i.succ)
      ((s.regularChain hc).strictMono (by change i.val < i.val + 1; omega)) hlate hd hj ∅ (by simp)
  have hpay (m : Fin n) : 1 + (if m ∈ A then (3 / 5 : ℝ) * x else 0) +
      (if m ∈ B then (3 / 10 : ℝ) * x else 0) ≤ w' m := by
    by_cases hmi : m = i
    · subst m
      have ha : i ∉ A := Finset.notMem_erase _ _
      have hb : i ∉ B := Finset.notMem_erase _ _
      simp only [ha, hb, if_false, add_zero, w', if_true]
      linarith only [hboost]
    have hleft := hPrior m.castSucc (fun h => m.isLt.ne (congrArg (fun a : Fin (n + 1) => a.val) h))
    by_cases hel : d2Eligible (π := π) C ∅ none m
    · obtain ⟨a, b, hE⟩ := ht.ordered_edges m.castSucc m.succ (by change m.val < m.val + 1; omega)
      change D1Edge I π (C m.castSucc) (C m.succ) a b at hE
      have hD := d1_actual_charge hE (E := ∅) s.d0 s.f1 hx hx' hleft (hPrior m.succ hel.1) (by simp)
      rcases d1_rank_cases hE with hr | hr | hr
      · simpa [A, B, w', w, d2Rank23, d2Rank4, hel, hr, hmi] using hD.1 (Or.inl hr)
      · simpa [A, B, w', w, d2Rank23, d2Rank4, hel, hr, hmi] using hD.1 (Or.inr hr)
      · simpa [A, B, w', w, d2Rank23, d2Rank4, hel, hr, hmi] using hD.2 hr
    · have hpred : 2 / 3 ≤ bfLoad I π (C m.castSucc) := by linarith only [hleft, hx]
      have hbase := s.residue_edge_unit hc hN m hpred
      simpa [A, B, d2Rank23, d2Rank4, hel, hmi, w', w] using hbase
  have hscaled : 4 / 5 - (12 / 5) * x ≤ (6 / 5) * bfLoad I π L := by linarith only [hpsize, hp]
  have hsum := light_last_weight_sum (Finset.univ : Finset (Fin n)) A B (Finset.subset_univ _) (Finset.subset_univ _)
    x ((6 / 5) * bfLoad I π L) w' hscaled (fun m _ => hpay m)
  have hsub : (∑ m : Fin n, w' m) = (∑ m : Fin n, w m) - 1 / 10 := by
    simp [w', Finset.sum_sub_distrib]
  simp only [Finset.card_univ, Fintype.card_fin, hsub] at hsum
  have hgain : 0 ≤ ((3 / 10 : ℝ) * (2 * A.card + B.card) - 12 / 5) * x :=
    mul_nonneg (by linarith only [halpha]) hx
  have hfirst : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (C 0) :=
    Finset.sum_nonneg (fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
  have he := d2_regular_weight_eq (π := π) C ∅ s.d0 s.f1
  change _ = _ + (∑ m : Fin n, w m) + _ at he
  exact hbad (s.residue_cap_of_regular_tenth hc hN (by omega) hbad hF (by linarith only [he, hsum, hgain, hfirst]))

/-- No non-small receipt returns to a regular bin after its regular
successor opens in a surviving regular residue. The three exhaustive load
regimes use their own aggregate corrections. -/
theorem no_late_nonsmall_after_regular_successor_of_residue {n : ℕ}
    (hc : s.regularBins.card = n + 1) (hN : s.NormalizedClassTrace)
    (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hF : s.freakyBins = ∅) (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10)
    (i : Fin n) {j : Fin I.n} (hlate : binOpener I π (s.regularChain hc i.succ) < j)
    (hd : finalDest I π j = s.regularChain hc i.castSucc) : I.size (π j) ≤ 1 / 6 := by
  by_cases hterminal : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
  · exact s.no_late_nonsmall_after_regular_successor_light_terminal hc hN hk hmod hbad hF hres hterminal i hlate hd
  by_cases hinternal : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
  · obtain ⟨k, hl⟩ := hinternal
    exact s.no_late_nonsmall_after_regular_successor_light_internal hc hN (by omega) hbad hF k hl i hlate hd
  have hall : ∀ b ∈ s.regularBins, 2 / 3 ≤ bfLoad I π b := by
    intro b hb
    obtain ⟨k, rfl⟩ := s.regularChain_index hc hb
    refine Fin.lastCases (le_of_not_gt hterminal) (fun a => le_of_not_gt (fun h => hinternal ⟨a, h⟩)) k
  exact s.no_late_nonsmall_after_regular_successor_all_large hc hN (by omega) hbad hF hall i hlate hd

/-- The no-small field of `E3SuccessorGeometry`, on the actual regular
residue and for every actual opening-order successor. The row-separation
field is independent and not assumed here. -/
theorem regular_residue_no_small (hN : s.NormalizedClassTrace)
    (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hF : s.freakyBins = ∅) (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10) :
    ∀ {n : ℕ} (hc : s.regularBins.card = n + 1) (i : Fin n),
      ∀ t ∈ receipts I π (s.regularChain hc i.succ).val I.n, 1 / 6 < I.size (π t) := by
  intro n hc i t ht
  have hlt : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  exact s.later_common_nonsmall_of_no_late hN
    (s.regularBins_subset_common (s.regularChain_mem hc i.castSucc))
    (s.regularBins_subset_common (s.regularChain_mem hc i.succ))
    ((s.regularChain hc).strictMono hlt)
    (fun _ htime hd => s.no_late_nonsmall_after_regular_successor_of_residue hc hN hk hmod hbad hF hres i htime hd) ht

end BFAbsolute.DosaSgall.ClassSelection
