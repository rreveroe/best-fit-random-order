import BFAbsolute.Tail.StockCell

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix

noncomputable section

/-- Minimal role stock per optimum bin for the frozen endpoint policy. Neutral
is not a thinned stock: its intended probability is the residual mass. -/
def roleDensity (b : DeficitBand) (i : Fin 1000) : Role → ℝ
  | .narrowMin => tripleLower b i / 2
  | .otherMin => max (tripleLower b i / 2 - 1 / (2 * 149)) 0
  | .broadMiddle => tripleLower b i / 2
  | .starter => (2 / 5) * cellLower i
  | .mate => (3 / 5) * cellLower i
  | .neutral => 0

theorem roleDensity_nonneg (b : DeficitBand) (i : Fin 1000) (r : Role) : 0 ≤ roleDensity b i r := by
  cases r <;> simp only [roleDensity]
  · exact div_nonneg (le_max_right _ _) (by norm_num)
  · exact le_max_right _ _
  · exact div_nonneg (le_max_right _ _) (by norm_num)
  · unfold cellLower; positivity
  · unfold cellLower; positivity
  · exact le_rfl

namespace NearCell

variable {I : Instance} (e : NearCell I)

theorem coreUpper_pos : 0 < coreUpper e.index := by
  have hi : (e.index.val : ℝ) < 1000 := by exact_mod_cast e.index.isLt
  unfold coreUpper cellLower
  linarith

/-- Actual labelled counts dominate the deterministic densities, with the
floor half charged at the endpoint scale rather than rounded up. -/
theorem reserved_count_lower (hk : 149 ≤ opt I) (r : Role) :
    roleDensity e.band e.index r * (opt I : ℝ) ≤ ((e.stock.reserved r).card : ℝ) := by
  have ht := e.triple_lower
  have h149 : (149 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
  cases r <;> simp only [roleDensity]
  · rw [e.stock.reserved_count_narrow]
    have h : ((tttRows e.assignment).card : ℝ) ≤ 2 * (halfUp (tttRows e.assignment).card : ℝ) := by
      exact_mod_cast (halfUp_bounds (tttRows e.assignment).card).2.1
    linarith only [ht, h]
  · rw [e.stock.reserved_count_other, max_mul_of_nonneg _ _ (Nat.cast_nonneg _), zero_mul]
    have hn (n : ℕ) : n ≤ 2 * (n / 2) + 1 := by omega
    have h : ((tttRows e.assignment).card : ℝ) ≤ 2 * (((tttRows e.assignment).card / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hn (tttRows e.assignment).card
    exact max_le (by linarith only [ht, h, h149]) (Nat.cast_nonneg _)
  · rw [e.stock.reserved_count_middle]
    have h : ((tttRows e.assignment).card : ℝ) ≤ 2 * (halfUp (tttRows e.assignment).card : ℝ) := by
      exact_mod_cast (halfUp_bounds (tttRows e.assignment).card).2.1
    linarith only [ht, h]
  · rw [e.stock.reserved_count_starter]
    linarith only [e.density_lo, (ltRank_bounds (ltRows e.assignment).card).2.1]
  · linarith only [e.density_lo, e.stock.reserved_count_mate]
  · rw [zero_mul]
    exact Nat.cast_nonneg _

/-- The five inventory fractions are the lower probabilities used for the
independent thinning step. The core indices are always the original labels. -/
theorem reserved_ratio_lower (hk : 149 ≤ opt I) (r : Role) :
    roleDensity e.band e.index r / coreUpper e.index ≤
      ((e.stock.reserved r).card : ℝ) / ((coreLabels I).card : ℝ) := by
  have hn : (0 : ℝ) < ((coreLabels I).card : ℝ) := by exact_mod_cast e.core_card_pos
  have h := e.reserved_count_lower hk r
  have h2 := e.core_upper
  have hp : 0 ≤ roleDensity e.band e.index r / coreUpper e.index :=
    div_nonneg (roleDensity_nonneg _ _ _) e.coreUpper_pos.le
  have hh := mul_le_mul_of_nonneg_left h2 hp
  have he : roleDensity e.band e.index r / coreUpper e.index * (coreUpper e.index * (opt I : ℝ)) =
      roleDensity e.band e.index r * (opt I : ℝ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ e.coreUpper_pos.ne']
  rw [he] at hh
  exact (le_div_iff₀ hn).mpr (hh.trans h)

/-- Frequencies refer to all cores and not to a population conditioned on a cut. -/
def actualRoleLabels (r : Role) : Finset (Label I) := (coreLabels I).filter (fun a => e.stock.roleOf a = r)

theorem actualRoleLabels_eq_reserved {r : Role} (hr : r ≠ .neutral) : e.actualRoleLabels r = e.stock.reserved r := by
  ext a
  unfold actualRoleLabels
  rw [Finset.mem_filter, e.stock.roleOf_eq_iff hr]
  exact ⟨And.right, fun h => ⟨e.stock.reserved_core h, h⟩⟩

theorem actual_role_ratio_lower (hk : 149 ≤ opt I) {r : Role} (hr : r ≠ .neutral) :
    roleDensity e.band e.index r / coreUpper e.index ≤
      ((e.actualRoleLabels r).card : ℝ) / ((coreLabels I).card : ℝ) := by
  rw [e.actualRoleLabels_eq_reserved hr]
  exact e.reserved_ratio_lower hk r

/-- Only these threshold regimes use the high-large correction. Their mark
uses labels of size strictly greater than two thirds, even with ties at u. -/
theorem highLarge_geometry (hz : e.regime = .r2 ∨ e.regime = .r3 ∨ e.regime = .r7)
    {a : Label I} (ha : a ∈ e.stock.highLarge) : (2 / 3 : ℝ) < I.size a := by
  have hv := e.threshold_ok
  have hs := (e.stock.highLarge_size ha).2
  rcases hz with h | h | h
  · rw [h] at hv
    exact (by linarith only [hv.2.1] : (2 / 3 : ℝ) < e.stock.u).trans_le hs
  · rw [h] at hv
    exact (by linarith only [hv.1, hv.2] : (2 / 3 : ℝ) < e.stock.u).trans_le hs
  · rw [h] at hv
    exact (by linarith only [hv.1, hv.2] : (2 / 3 : ℝ) < e.stock.u).trans_le hs

end NearCell

end

end BFAbsolute.Tail
