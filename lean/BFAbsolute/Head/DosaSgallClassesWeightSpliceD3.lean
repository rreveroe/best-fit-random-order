import BFAbsolute.Head.DosaSgallClassesWeightSpliceTerminal
import BFAbsolute.Head.DosaSgallClassesWeightSpliceLight
import BFAbsolute.Head.DosaSgallClassCountsActual
import BFAbsolute.Head.DosaSgallStructureLowOpt
import BFAbsolute.Head.DosaSgallStructureD3

/-! Actual exclusion of low-alpha D.3 cases for the empty regular reservation
and the large-freaky singleton reservation in Proposition 4.12. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- The exact two reservations used for the initial two-tenths comparison.
The regular case reserves nothing. The large-freaky case carries the actual
competitor index, its reserved witness, and the designated small singleton. -/
inductive TerminalReservation {n : ℕ} (hc : s.regularBins.card = n + 1) :
    Finset (Fin I.n) → Option (Fin (n + 1) × Fin I.n) → Prop where
  | regular (hF : s.freakyBins = ∅) : TerminalReservation hc ∅ none
  | freaky (F : Fin (bins I π)) (g : Fin (n + 1)) (j₀ g₀ : Fin I.n)
      (hF : F ∈ s.freakyBins) (hFl : 2 / 3 ≤ bfLoad I π F)
      (hd : s.d0 = some (π j₀)) (hg : finalDest I π g₀ = s.regularChain hc g)
      (hr : 1 < bfLoad I π F + I.size (π g₀))
      (hGF : 1 + I.size (π j₀) < bfLoad I π F + bfLoad I π (s.regularChain hc g)) :
      TerminalReservation hc {g₀} (some (g, g₀))

private theorem strict_h_weight (hn : 5 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) < ∑ b ∈ s.hBins, bfWeight I π s.d0 s.f1 b := by
  cases h : s.d0 with
  | none => simpa only [h] using s.hBins_weight_no_d0 h (Finset.card_pos.mp (by omega))
  | some a => simpa only [h] using s.hBins_weight_of_d0 h (by omega)

/-- The actual weights outside the retained regular chain pay strictly for
all other bins, in both reservations used in Proposition 4.12. -/
theorem terminal_outside_charge {n : ℕ} (hc : s.regularBins.card = n + 1)
    {E : Finset (Fin I.n)} {mark : Option (Fin (n + 1) × Fin I.n)}
    (h : s.TerminalReservation hc E mark) (hn : 5 ≤ s.hBins.card) :
    (bins I π : ℝ) - (n + 1 : ℝ) +
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 < s.classifiedWeight := by
  have hH := s.strict_h_weight hn
  have hB := s.bigBins_weight
  have hsum := s.classBins_sum_weight
  rw [sum_bfWeight] at hsum
  change _ = s.classifiedWeight at hsum
  have hcount : (s.hBins.card : ℝ) + s.bigBins.card + s.commonBins.card = bins I π := by
    exact_mod_cast s.classBins_card
  cases h with
  | regular hF =>
    have he : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
    have hsize : (s.commonBins.card : ℝ) = n + 1 := by
      exact_mod_cast (congrArg Finset.card he |>.trans hc)
    have hR := s.regularChain_weight_eq_sub_reserved hc ∅ (by simp)
    rw [← he, Finset.sum_empty, sub_zero] at hR
    linarith only [hcount, hsize, hsum, hR, hH, hB]
  | freaky F g j₀ g₀ hF hFl hd hg hr hGF =>
    have he := s.freakyBins_eq_singleton hF
    have hsize : (s.commonBins.card : ℝ) = (n + 1 : ℝ) + 1 := by
      have hn := s.regular_freaky_card
      rw [he, Finset.card_singleton, hc] at hn
      exact_mod_cast hn.symm
    have hbonus : 1 ≤ bfWeight I π s.d0 s.f1 F + modifiedBonus I.size s.d0 s.f1 (π g₀) :=
      s.freaky_large_local hF hr hFl
    have hR := s.regularChain_weight_eq_sub_reserved hc {g₀} (by
      intro j hj
      simpa only [Finset.mem_singleton.mp hj, hg] using s.regularChain_mem hc g)
    rw [Finset.sum_singleton] at hR
    have hC : (∑ b ∈ s.commonBins, bfWeight I π s.d0 s.f1 b) =
        (∑ b ∈ s.regularBins, bfWeight I π s.d0 s.f1 b) + bfWeight I π s.d0 s.f1 F := by
      rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint, he, Finset.sum_singleton]
    linarith only [hcount, hsize, hsum, hR, hH, hB, hC, hbonus]

private theorem measured_count_actual {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 7 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) :
    17 * opt I < 10 * bins I π ∧ opt I + (10 * bins I π - 17 * opt I) < 2 * (n + 1) := by
  have hb : 17 * opt I < 10 * bins I π := by omega
  let τ := 10 * bins I π - 17 * opt I
  have ht : 1 ≤ τ := by dsimp [τ]; omega
  have hreal : (17 : ℝ) * opt I + (τ : ℝ) = 10 * (bins I π : ℝ) := by
    exact_mod_cast (show 17 * opt I + τ = 10 * bins I π by dsimp [τ]; omega)
  have hcnt := s.regular_count_actual hN hk hbad (τ : ℝ) (by exact_mod_cast ht) (by linarith only [hreal])
  have hcnt' : ((opt I : ℝ) + (τ : ℝ)) < 2 * (↑(n + 1) : ℝ) := by rw [← hc]; linarith only [hcnt]
  exact ⟨hb, by exact_mod_cast hcnt'⟩

private theorem regular_big_count {n : ℕ} (hc : s.regularBins.card = n + 1)
    {E : Finset (Fin I.n)} {mark : Option (Fin (n + 1) × Fin I.n)}
    (h : s.TerminalReservation hc E mark) :
    bins I π ≤ (s.regularBins ∪ s.bigBins).card + opt I + 1 := by
  have hV : (s.regularBins ∪ s.bigBins).card = s.regularBins.card + s.bigBins.card :=
    Finset.card_union_of_disjoint ((s.classBins_disjoint (c := .common) (d := .big) (by decide)).mono_left
      s.regularBins_subset_common)
  have hn := s.classified_card
  have hh := s.hBins_card_le_opt
  have hsum := s.hBins_card
  rw [hV]
  cases h with
  | regular he => rw [he, Finset.card_empty] at hn; omega
  | freaky F g j₀ g₀ hF hFl hd hg hr hGF => rw [s.freakyBins_eq_singleton hF, Finset.card_singleton] at hn; omega

/-- Actual D.3 exclusion for both initial reservations, at `OPT ≥ 8`.
This uses measured BF excess, not a residue inferred from the target weight
bound. It does not cover arbitrary two-item reservations used later. -/
theorem terminal_alpha_actual {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {E : Finset (Fin I.n)} {mark : Option (Fin (n + 1) × Fin I.n)}
    (h : s.TerminalReservation hc E mark) (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3) :
    8 ≤ d2Alpha (π := π) (s.regularChain hc).toEmbedding E mark := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let L := C (Fin.last n)
  let x := ((2 / 3 : ℝ) - bfLoad I π L) / 2
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl.le) (by norm_num)
  have hhalf : 1 / 2 ≤ bfLoad I π L :=
    (s.common_load_gt_half_of_violation hN (by omega) (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))).le
  have hlight : bfLoad I π L = 2 / 3 - 2 * x := by dsimp [x]; ring
  have hE : E.card ≤ 2 := by cases h <;> simp
  obtain ⟨hv, hρ⟩ := s.measured_count_actual hc hN (by omega) hbad
  have htpos : 0 < 10 * bins I π - 17 * opt I := by omega
  by_cases hsmall : opt I ≤ 9
  · exact (d3_no_opt_eight_nine ht hx hhalf hlight hk hsmall hv hρ).elim
  by_cases hlarge : 22 ≤ opt I
  · exact (d2_alpha_count ht mark hE).2.1 (by omega)
  by_cases hspec : opt I = 14 ∨ opt I = 17
  · by_contra! hα
    have hr := d3_special_rank_requirements ht mark hE hv hρ hα
    let V := s.regularBins ∪ s.bigBins
    have hCV (i : Fin (n + 1)) : C i ∈ V := Finset.mem_union_left _ (s.regularChain_mem hc i)
    have hV (b) (hb : b ∈ V) : (∃ i, C i = b) ∨ 5 / 6 ≤ bfLoad I π b :=
      (Finset.mem_union.mp hb).imp (fun h => s.regularChain_index hc h)
        (fun h => ((s.mem_bigBins b).mp h).2.2)
    have hvc : bins I π ≤ V.card + opt I + 1 := s.regular_big_count hc h
    rcases hspec with h14 | h17
    · obtain ⟨hB, hreg, hr4, htight⟩ := hr.1 h14
      by_cases hfour : 4 ≤ (d2Rank4 (π := π) C E mark).card
      · exact d3_no_special_opt_of_ranks ht mark V hCV hV hx hhalf hlight
          (Or.inl ⟨h14, hB, Or.inl ⟨hfour, by omega⟩⟩)
      by_cases hv10 : 10 ≤ V.card
      · exact d3_no_special_opt_of_ranks ht mark V hCV hV hx hhalf hlight
          (Or.inl ⟨h14, hB, Or.inr ⟨hr4, hv10⟩⟩)
      change 3 ≤ (d2Rank4 (π := π) C E mark).card at hr4
      have hthree : (d2Rank4 (π := π) C E mark).card = 3 := by omega
      obtain ⟨hB24, hreg9, _⟩ := htight hthree
      cases h with
      | regular hF =>
        have hV' : V.card = s.regularBins.card + s.bigBins.card :=
          Finset.card_union_of_disjoint ((s.classBins_disjoint (c := .common) (d := .big) (by decide)).mono_left
            s.regularBins_subset_common)
        have he : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
        have hcount := s.classBins_card
        rw [he] at hcount
        have hh := s.hBins_card_le_opt
        omega
      | freaky F g j₀ g₀ hF hFl hd hg hgl hGF =>
        obtain ⟨D, j, hD, hDs, he⟩ := s.hBins_contains_d0 hd
        have hj : j = j₀ := π.injective he
        subst j
        have hFout (i : Fin (n + 1)) : F ≠ C i := by
          intro e
          exact Finset.disjoint_left.mp s.regular_freaky_disjoint (e.symm ▸ s.regularChain_mem hc i) hF
        have hDout (i : Fin (n + 1)) : D ≠ C i := by
          intro e
          exact Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hD)
            (e.symm ▸ s.regularBins_subset_common (s.regularChain_mem hc i))
        have hDF : D ≠ F := by
          intro e
          exact Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hD)
            (e.symm ▸ s.freakyBins_subset_common hF)
        exact d3_no_fourteen_freaky_tight ht g F D hFout hDout hDF hg hDs
          (by simpa only [add_comm (bfLoad I π F)] using hGF) h14 hB24 hreg9 hr4 hx hhalf hlight
    · obtain ⟨hB, hreg, hr4⟩ := hr.2 h17
      exact d3_no_special_opt_of_ranks ht mark V hCV hV hx hhalf hlight (Or.inr ⟨h17, hB, hr4, by omega⟩)
  · have hW : s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
      rw [classifiedWeight, ← sum_bfWeight]
      exact s.bins_weight_le_opt
    exact (d3_no_middle_opt_with_outside_charge ht mark s.d0 s.f1 hx hhalf hlight hE
      (by omega) (by omega) (fun he => hspec (Or.inl he)) (fun he => hspec (Or.inr he)) hv hρ
      (s.terminal_outside_charge hc h (s.five_hBins_of_violation (by omega) hbad)) hW).elim

/-- The classified terminal-light chain has the capped retained bound,
for either of the two actual initial reservations. -/
theorem terminal_floor_actual {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {E : Finset (Fin I.n)} {mark : Option (Fin (n + 1) × Fin I.n)}
    (h : s.TerminalReservation hc E mark) (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3) :
    (n + 1 : ℝ) - 1 / 5 ≤ d2FloorWeight (s.regularChain hc).toEmbedding E := by
  let L := (s.regularChain hc).toEmbedding (Fin.last n)
  let x := ((2 / 3 : ℝ) - bfLoad I π L) / 2
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl.le) (by norm_num)
  have hhalf : 1 / 2 ≤ bfLoad I π L :=
    (s.common_load_gt_half_of_violation hN (by omega)
      (s.regularBins_subset_common (s.regularChain_mem hc (Fin.last n)))).le
  have he : bfLoad I π L = 2 / 3 - 2 * x := by dsimp [x]; ring
  exact d2_floor_of_alpha ht mark hx hhalf he (s.terminal_alpha_actual hc hN hk hbad h ht hl)

/-- Proposition 4.12 on a terminal-light regular chain with the actual
empty or large-freaky singleton reservation. -/
theorem classified_weight_terminal_actual {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hN : s.NormalizedClassTrace) (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {E : Finset (Fin I.n)} {mark : Option (Fin (n + 1) × Fin I.n)}
    (h : s.TerminalReservation hc E mark) (ht : D2Trace I π (s.regularChain hc).toEmbedding E)
    (hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  have hfloor := s.terminal_floor_actual hc hN hk hbad h ht hl
  have hle : d2FloorWeight (s.regularChain hc).toEmbedding E ≤
      d2RegularWeight (π := π) (s.regularChain hc).toEmbedding E s.d0 s.f1 := by
    unfold d2FloorWeight d2RegularWeight
    apply Finset.sum_le_sum
    intro i _
    apply add_le_add_left
    exact Finset.sum_le_sum (fun j _ => bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  have houtside := s.terminal_outside_charge hc h (s.five_hBins_of_violation (by omega) hbad)
  refine ⟨by linarith only [hfloor, hle, houtside], ?_⟩
  rw [classifiedWeight, ← sum_bfWeight]
  exact s.bins_weight_le_opt

/-- Proposition 4.12's exact strict two-tenths comparison on an actual
normalized rational violation with `OPT ≥ 8`. This theorem does not use a
residue premise and does not claim the final cap. -/
theorem classified_weight_of_normalized_violation (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) :
    (bins I π : ℝ) - 1 / 5 < s.classifiedWeight ∧
      s.classifiedWeight ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  classical
  by_cases hf : s.freakyBins.Nonempty
  · obtain ⟨F, hF⟩ := hf
    by_cases hFl : bfLoad I π F < 2 / 3
    · exact s.classified_weight_freaky_light hN.classPairs hN.laterRefusal (by omega) hbad hF hFl
    have hLarge : 2 / 3 ≤ bfLoad I π F := le_of_not_gt hFl
    obtain ⟨G, hG⟩ := (s.mem_freakyBins F).mp hF
    have hR := Finset.card_pos.mpr ⟨G, s.competitor_regular hG⟩
    obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hR)
    by_cases hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
    · obtain ⟨g, j₀, g₀, _, hd, hg, _, _, hr, hGF, ht⟩ := s.exists_d2_freaky_data hN hc hF
      exact s.classified_weight_terminal_actual hc hN hk hbad
        (.freaky F g j₀ g₀ hF hLarge hd hg hr hGF) ht hl
    by_cases hi : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
    · obtain ⟨k, hkl⟩ := hi
      exact s.classified_weight_freaky_light_internal hN (by omega) hbad hc hF hLarge k hkl
    · apply s.classified_weight_freaky_all_large hN (by omega) hbad hc hF hLarge
      intro b hb
      obtain ⟨i, rfl⟩ := s.regularChain_index hc hb
      induction i using Fin.lastCases with
      | last => exact le_of_not_gt hl
      | cast j => exact le_of_not_gt (fun h => hi ⟨j, h⟩)
  · have hF := Finset.not_nonempty_iff_eq_empty.mp hf
    by_cases hR : s.regularBins.Nonempty
    · obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hR))
      by_cases hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
      · exact s.classified_weight_terminal_actual hc hN hk hbad (.regular hF) (s.d2Trace_empty hN.classPairs hc) hl
      by_cases hi : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
      · obtain ⟨k, hkl⟩ := hi
        exact s.classified_weight_regular_light_internal hN.classPairs (by omega) hbad hF hc k hkl
      · apply s.classified_weight_regular_all_large hN.classPairs (by omega) hbad hF
        intro b hb
        obtain ⟨i, rfl⟩ := s.regularChain_index hc hb
        induction i using Fin.lastCases with
        | last => exact le_of_not_gt hl
        | cast j => exact le_of_not_gt (fun h => hi ⟨j, h⟩)
    · exact s.classified_weight_regular_all_large hN.classPairs (by omega) hbad hF
        (fun b hb => (hR ⟨b, hb⟩).elim)

/-- The common baseline is capped in all three regular cases; this is the
input for paying an internal ordinary H bonus separately at the residue. -/
theorem capped_common_regular_actual (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10) (hF : s.freakyBins = ∅) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight (I := I) (π := π) b := by
  classical
  by_cases hR : s.regularBins.Nonempty
  · obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hR))
    by_cases hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
    · have hh := s.terminal_floor_actual hc hN hk hbad (.regular hF) (s.d2Trace_empty hN.classPairs hc) hl
      have he : s.commonBins = s.regularBins := by rw [← s.regular_freaky_union, hF, Finset.union_empty]
      rw [he, hc, Nat.cast_succ]
      rwa [s.regularChain_floor_eq_empty hc] at hh
    by_cases hi : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
    · obtain ⟨k, hkl⟩ := hi
      exact s.capped_common_regular_light_internal hN.classPairs hF hc k hkl
    · apply s.capped_common_regular_all_large hN.classPairs hF
      intro b hb
      obtain ⟨i, rfl⟩ := s.regularChain_index hc hb
      induction i using Fin.lastCases with
      | last => exact le_of_not_gt hl
      | cast j => exact le_of_not_gt (fun h => hi ⟨j, h⟩)
  · exact s.capped_common_regular_all_large hN.classPairs hF (fun b hb => (hR ⟨b, hb⟩).elim)

/-- Add the capped local freaky payment to the retained regular floor,
restoring exactly the reserved receipt's floor once. -/
theorem capped_common_freaky_of_floor {n : ℕ} (hc : s.regularBins.card = n + 1)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (hFl : 2 / 3 ≤ bfLoad I π F)
    {g : Fin (n + 1)} {g₀ : Fin I.n} (hg : finalDest I π g₀ = s.regularChain hc g)
    (hr : 1 < bfLoad I π F + I.size (π g₀))
    (hret : (n + 1 : ℝ) - 1 / 5 ≤ d2FloorWeight (s.regularChain hc).toEmbedding {g₀}) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight (I := I) (π := π) b := by
  rw [s.regularChain_floor_eq_singleton hc hg] at hret
  let f₁ := binOpener I π F
  obtain ⟨G, hFG⟩ := (s.mem_freakyBins F).mp hF
  have hf : 1 / 2 < I.size (π f₁) := s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hFG.1)
  have hlocal : 1 ≤ floorBinWeight F + bonusFloor (I.size (π g₀)) := by
    have hh := amortize_two (bfLoad I π F) (I.size (π f₁)) (I.size (π g₀))
      (bonusFloor (I.size (π f₁))) (bonusFloor (I.size (π g₀))) hFl (by linarith only [hFl, hf]) hr le_rfl le_rfl
    have hfB := Finset.single_le_sum (f := fun j => bonusFloor (I.size (π j)))
      (fun j _ => bonusFloor_nonneg _) (binOpener_mem I π F)
    rw [floorBinWeight_eq F]
    linarith only [hh, hfB]
  have he := s.freakyBins_eq_singleton hF
  have hcount : (s.commonBins.card : ℝ) = (n + 1 : ℝ) + 1 := by
    have hh := s.regular_freaky_card
    rw [he, Finset.card_singleton, hc] at hh
    exact_mod_cast hh.symm
  have hsum : (∑ b ∈ s.commonBins, floorBinWeight b) =
      (∑ b ∈ s.regularBins, floorBinWeight b) + floorBinWeight F := by
    rw [← s.regular_freaky_union, Finset.sum_union s.regular_freaky_disjoint, he, Finset.sum_singleton]
  linarith only [hret, hlocal, hcount, hsum]

/-- Capped light-terminal common baseline in the large-freaky case. -/
theorem capped_common_freaky_terminal_actual (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {n : ℕ} (hc : s.regularBins.card = n + 1) {F : Fin (bins I π)} (hF : F ∈ s.freakyBins)
    (hFl : 2 / 3 ≤ bfLoad I π F)
    (hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight (I := I) (π := π) b := by
  obtain ⟨g, j₀, g₀, _, hd, hg, _, _, hr, hGF, ht⟩ := s.exists_d2_freaky_data hN hc hF
  exact s.capped_common_freaky_of_floor hc hF hFl hg hr
    (s.terminal_floor_actual hc hN hk hbad (.freaky F g j₀ g₀ hF hFl hd hg hr hGF) ht hl)

/-- The capped common baseline in all three large-freaky cases. The
certified singleton reservation is shared by the selected regular-chain
case and the local freaky payment. -/
theorem capped_common_freaky_large_actual (hN : s.NormalizedClassTrace)
    (hk : 8 ≤ opt I) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (hFl : 2 / 3 ≤ bfLoad I π F) :
    (s.commonBins.card : ℝ) - 1 / 5 ≤ ∑ b ∈ s.commonBins, floorBinWeight (I := I) (π := π) b := by
  obtain ⟨G, hG⟩ := (s.mem_freakyBins F).mp hF
  have hR := Finset.card_pos.mpr ⟨G, s.competitor_regular hG⟩
  obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hR)
  obtain ⟨g, j₀, g₀, _, hd, hg, _, _, hr, hGF, ht⟩ := s.exists_d2_freaky_data hN hc hF
  apply s.capped_common_freaky_of_floor hc hF hFl hg hr
  by_cases hl : bfLoad I π (s.regularChain hc (Fin.last n)) < 2 / 3
  · exact s.terminal_floor_actual hc hN hk hbad (.freaky F g j₀ g₀ hF hFl hd hg hr hGF) ht hl
  by_cases hi : ∃ k : Fin n, bfLoad I π (s.regularChain hc k.castSucc) < 2 / 3
  · obtain ⟨k, hkl⟩ := hi
    let x : ℝ := 2 / 3 - bfLoad I π (s.regularChain hc k.castSucc)
    have hx : 0 < x := sub_pos.mpr hkl
    have heq : bfLoad I π (s.regularChain hc k.castSucc) = 2 / 3 - x := by dsimp [x]; ring
    linarith only [hx, d2_floor_light_internal ht k hx heq]
  · apply d2_floor_all_large ht
    intro i
    induction i using Fin.lastCases with
    | last => exact le_of_not_gt hl
    | cast j => exact le_of_not_gt (fun hj => hi ⟨j, hj⟩)

end BFAbsolute.DosaSgall.ClassSelection
