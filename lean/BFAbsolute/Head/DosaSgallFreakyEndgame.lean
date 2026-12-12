import BFAbsolute.Head.DosaSgallStructureTerminalRank
import BFAbsolute.Head.DosaSgallFreakyParityActual
import BFAbsolute.Head.DosaSgallClassCountsActual

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- All freaky large-residue cases, given the H-family saturation obtained
from the capped common charge. The opening-order split is actual; no rank
hypothesis is left for the caller. -/
theorem cap_freaky_large_residue_of_saturation (hN : s.NormalizedClassTrace)
    (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hres : (bins I π : ℝ) = (17 / 10 : ℝ) * (opt I : ℝ) + 1 / 10)
    (hsat : s.hBins.card = opt I) (hne : s.freakyBins.Nonempty) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  by_contra hbad
  obtain ⟨F, hF⟩ := hne
  by_cases hlight : bfLoad I π F < 2 / 3
  · exact hbad (s.tr_cap_light_freaky hN (by omega) hbad hF hlight)
  have hB := s.regular_count_actual hN (by omega) hbad 1 le_rfl (by rw [hres])
  have hBigR : 2 ≤ s.regularBins.card := by
    have ho : (17 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
    have h : (1 : ℝ) < (s.regularBins.card : ℝ) := by linarith only [hB, ho]
    have hn : 1 < s.regularBins.card := by exact_mod_cast h
    omega
  obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero (show s.regularBins.card ≠ 0 by omega)
  have hn : 0 < n := by omega
  let C := s.regularChain hc
  let j₀ : Fin n := ⟨0, hn⟩
  have h0 : (0 : Fin (n + 1)) < j₀.succ := Nat.zero_lt_succ _
  have hR₁ := s.regularChain_mem hc (0 : Fin (n + 1))
  have hR₂ := s.regularChain_mem hc j₀.succ
  by_cases hLate : C j₀.succ < F
  · exact hbad (s.tr_cap_late_freaky_residue hc hN hk hmod hres (hsat.symm ▸ hk)
      (s.regularBins_subset_common hR₁) (s.regularBins_subset_common hR₂)
      (C.strictMono h0) hLate hF)
  have hEarly : F < C j₀.succ := by
    apply lt_of_le_of_ne (le_of_not_gt hLate)
    intro he
    exact (Finset.mem_sdiff.mp hR₂).2 (he ▸ hF)
  by_cases hRank : ∃ i : Fin n, 3 ≤ (d1Medium I π (C i.succ)).card
  · obtain ⟨i, hi⟩ := hRank
    have hOrder : j₀.succ ≤ i.succ := by change 0 + 1 ≤ i.val + 1; omega
    exact hbad (s.fr_cap_early_rank_three_of_residue hc hN hk hmod hres hF i
      (hEarly.trans_le (C.monotone hOrder)) hi)
  have hAll (i : Fin n) : (d1Medium I π (C i.succ)).card = 2 := by
    have hi : (0 : Fin (n + 1)) < i.succ := Nat.zero_lt_succ _
    obtain ⟨a, b, he⟩ := s.d1Edge_of_common_regular hN.classPairs
      (s.regularBins_subset_common hR₁) (s.regularChain_mem hc i.succ) (C.strictMono hi)
    have h := d1_rank_cases he
    dsimp only at h
    rcases h with h | h | h
    · exact h
    · change (d1Medium I π (C i.succ)).card = 3 at h
      exact False.elim (hRank ⟨i, h.ge⟩)
    · change (d1Medium I π (C i.succ)).card = 4 at h
      exact False.elim (hRank ⟨i, by rw [h]; decide⟩)
  exact hbad (s.freaky_parity_cap_actual_rank_two hc hn hN hk hres hsat hF hEarly hAll)

end BFAbsolute.DosaSgall.ClassSelection
