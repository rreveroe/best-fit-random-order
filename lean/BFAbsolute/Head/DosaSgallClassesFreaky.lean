import BFAbsolute.Head.DosaSgallClassesRegular

/-! The actual freaky witness and singleton reservation on the regular chain. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

theorem freakyBins_eq_singleton {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) :
    s.freakyBins = {F} := by
  ext b
  rw [Finset.mem_singleton]
  exact ⟨fun hb => s.freakyBins_subsingleton hb hF, fun h => h.symm ▸ hF⟩

/-- The second receipt of a normalized opening pair precedes the opener
of any later bin. Adjacency gives `≤`; distinct destinations exclude equality. -/
theorem second_lt_later_opener (h : s.AdjacentClassPairs) {b c : Fin (bins I π)}
    (hbc : b < c) (hb : (receipts I π b.val I.n).card ≠ 1) :
    binSecond I π b hb < binOpener I π c := by
  have hlt := binOpener_strictMono I π hbc
  have ha := h b hb
  have hp := (s.adjacentPair_of_classPairs h b hb).second_dest
  have hn : binSecond I π b hb ≠ binOpener I π c := by
    intro he
    rw [he, finalDest_binOpener] at hp
    exact hbc.ne hp.symm
  exact lt_of_le_of_ne (show (binSecond I π b hb).val ≤ (binOpener I π c).val from by omega) hn

/-- Lemma 4.3(i) on the actual designated special bin and actual compatible
common competitor. The small label and its capacity come from the selected
optimal row, not a separate packing hypothesis. -/
theorem freakyCompetitor_witness (h : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {F G : Fin (bins I π)} (hFG : s.FreakyCompetitor F G) :
    ∃ (hF : (receipts I π F.val I.n).card ≠ 1) (j₀ g₀ : Fin I.n),
      s.d0 = some (π j₀) ∧ binSecond I π F hF < g₀ ∧ finalDest I π g₀ = G ∧
      RefusesAt I π F g₀ ∧ 1 < bfLoad I π F + I.size (π g₀) ∧
      1 + I.size (π j₀) < bfLoad I π F + bfLoad I π G := by
  obtain ⟨hF, hfit⟩ := hFG.2.2.2.2
  let f₁ := binOpener I π F
  have hf₁ : s.f1 = some (π f₁) := (s.specialBin_eq_some_iff F).mp hFG.1
  obtain ⟨a, ha, hrow⟩ := s.row_of_f1 _ hf₁
  obtain ⟨b₀, j₀, hs, rfl⟩ := s.small_of_d0 a ha
  have hsize : I.size (π j₀) + I.size (π f₁) ≤ 1 := by
    apply s.coRow_sizes_le _ hrow
    intro he
    linarith [congrArg I.size he, hs.2, s.f1_huge _ hf₁]
  have hpair := s.adjacentPair_of_classPairs h F hF
  have hG : IsOpenAt I π G f₁ := by
    change G.val < (stateAfter I π f₁.val).length
    rw [(binOpener_opens I π F).2]
    exact hFG.2.2.2.1
  obtain ⟨g₀, ht, hg, hr, hrf, hsizes⟩ :=
    freaky_witness (noFitsAfterLast_of_laterRefusal hv) hFG.2.2.2.1.ne.symm
      hpair.first_dest hpair.second_dest hpair.opens hpair.adjacent hG hsize (le_of_not_gt hfit)
  exact ⟨hF, j₀, g₀, ha, ht, hg, hr, hrf, hsizes⟩

/-- Lemma 4.3(ii) on two common bins preceding the actual freaky bin. -/
theorem freaky_bin_two_predecessors (h : s.AdjacentClassPairs) (hv : LaterRefusal I π)
    {A B F : Fin (bins I π)} (hF : F ∈ s.freakyBins) (ha : A ∈ s.commonBins) (hb : B ∈ s.commonBins)
    (hab : A < B) (hbf : B < F) :
    2 / 3 < bfLoad I π F ∧ 2 < bfLoad I π A + bfLoad I π B + bfLoad I π F := by
  obtain ⟨G, hg⟩ := (s.mem_freakyBins F).mp hF
  have hB := (s.mem_commonBins B).mp hb
  have hF' := (s.mem_commonBins F).mp hg.2.1
  have hFne : s.specialBin ≠ some B := fun he => hbf.ne (Option.some.inj (he.symm.trans hg.1))
  have hsmall := hB.2.1.resolve_right hFne
  have hAopen : IsOpenAt I π A (binOpener I π B) := by
    change A.val < (stateAfter I π (binOpener I π B).val).length
    rwa [(binOpener_opens I π B).2]
  exact freaky_two_predecessors (noFitsAfterLast_of_laterRefusal hv)
    (s.adjacentPair_of_classPairs h B hB.1) (s.adjacentPair_of_classPairs h F hF'.1)
    hAopen (s.second_lt_later_opener h hbf hB.1) ((s.mem_commonBins A).mp ha).2.2 hB.2.2 hF'.2.2
    hsmall (s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hg.1))

/-- A reserved freaky witness is never an opening receipt of any regular
bin: it goes to `G` after the second receipt of the later bin `F`. -/
theorem d2Trace_single_freaky (h : s.AdjacentClassPairs) {n : ℕ} (hc : s.regularBins.card = n + 1)
    {F G : Fin (bins I π)} (hFG : s.FreakyCompetitor F G)
    {hF : (receipts I π F.val I.n).card ≠ 1} {g₀ : Fin I.n}
    (ht : binSecond I π F hF < g₀) (hg : finalDest I π g₀ = G) :
    D2Trace I π (s.regularChain hc).toEmbedding {g₀} := by
  apply s.d2Trace_of_unreserved_openers h hc {g₀}
  intro i
  dsimp only
  intro hb
  let b := s.regularChain hc i.succ
  let c := binOpener I π b
  let d := binSecond I π b hb
  have hp := s.adjacentPair_of_classPairs h b hb
  have help (j : Fin I.n) (hj : finalDest I π j = b) (hjd : j ≤ d) : j ∉ ({g₀} : Finset (Fin I.n)) := by
    intro hmem
    have he := Finset.mem_singleton.mp hmem
    have hbG : b = G := hj.symm.trans (he ▸ hg)
    have hbf : b < F := hbG.symm ▸ hFG.2.2.2.1
    have hlt := s.second_lt_later_opener h hbf hb
    exact (not_lt_of_ge (he ▸ hjd)) (hlt.trans ((binOpener_lt_binSecond I π F hF).trans ht))
  exact ⟨help c hp.first_dest (binOpener_lt_binSecond I π b hb).le, help d hp.second_dest le_rfl⟩

/-- Full actual singleton-reservation data for Appendix D.2: an actual common
competitor, its position in the regular chain, and the later certified
witness. The D.2 trace uses this same reserved receipt. -/
theorem exists_d2_freaky_data (h : s.NormalizedClassTrace) {n : ℕ} (hc : s.regularBins.card = n + 1)
    {F : Fin (bins I π)} (hF : F ∈ s.freakyBins) :
    ∃ (i : Fin (n + 1)) (j₀ g₀ : Fin I.n),
      s.FreakyCompetitor F (s.regularChain hc i) ∧
      s.d0 = some (π j₀) ∧ finalDest I π g₀ = s.regularChain hc i ∧
      (∃ hb : (receipts I π F.val I.n).card ≠ 1, binSecond I π F hb < g₀) ∧
      RefusesAt I π F g₀ ∧ 1 < bfLoad I π F + I.size (π g₀) ∧
      1 + I.size (π j₀) < bfLoad I π F + bfLoad I π (s.regularChain hc i) ∧
      D2Trace I π (s.regularChain hc).toEmbedding {g₀} := by
  obtain ⟨G, hG⟩ := (s.mem_freakyBins F).mp hF
  obtain ⟨i, hi⟩ := s.regularChain_index hc (s.competitor_regular hG)
  obtain ⟨hb, j₀, g₀, hd₀, htime, hg, hr, hrf, hload⟩ :=
    s.freakyCompetitor_witness h.classPairs h.laterRefusal hG
  exact ⟨i, j₀, g₀, hi.symm ▸ hG, hd₀, hg.trans hi.symm, ⟨hb, htime⟩, hr, hrf,
    hi.symm ▸ hload, s.d2Trace_single_freaky h.classPairs hc hG htime hg⟩

end ClassSelection
end BFAbsolute.DosaSgall
