import BFShared.Ratio

namespace BFAsymptotic
open BFShared Filter

/-- ASY-U-LIMIT: the shared fixed-optimum layers preserve uniform eventual
bounds over instances. This lemma does not provide the uniform cost bound. -/
theorem rho_le_of_uniform_tail (L : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ I : Instance,
      K ≤ opt I → ratio I ≤ L + ε) : rhoInf ≤ L := by
  have hl : IsCoboundedUnder (· ≤ ·) (atTop : Filter ℕ) Up :=
    isCoboundedUnder_le_of_le atTop (fun k => (up_mem_Icc k).1)
  have hu : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) Up :=
    isBoundedUnder_of ⟨2, fun k => (up_mem_Icc k).2⟩
  unfold rhoInf
  apply (limsup_le_iff' hl hu).2
  intro y hy
  obtain ⟨K, hK⟩ := h (y - L) (sub_pos.mpr hy)
  apply eventually_atTop.mpr
  refine ⟨max K 1, fun k hk => ?_⟩
  have hk' : 0 < k := Nat.one_pos.trans_le ((le_max_right K 1).trans hk)
  apply up_le hk'
  intro I he
  have hr := hK I (he ▸ (le_max_left K 1).trans hk)
  simpa [add_comm L (y - L)] using hr

/-- ASY-L-LIMIT: one only needs an unbounded family of optimum sizes. -/
theorem le_rho_of_cofinal_witnesses (L : ℝ)
    (h : ∀ K : ℕ, ∃ I : Instance, K ≤ opt I ∧ L ≤ ratio I) : L ≤ rhoInf := by
  have hu : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) Up :=
    isBoundedUnder_of ⟨2, fun k => (up_mem_Icc k).2⟩
  unfold rhoInf
  apply le_limsup_of_frequently_le ?_ hu
  apply frequently_atTop.mpr
  intro K
  obtain ⟨I, hI, hL⟩ := h K
  exact ⟨opt I, hI, hL.trans (ratio_le_up I)⟩

end BFAsymptotic
