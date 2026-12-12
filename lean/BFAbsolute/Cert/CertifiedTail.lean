import BFAbsolute.Cert.CellArithmetic
import BFAbsolute.Tail.ActualBill
import BFAbsolute.Tail.ScoreSwapVariance

namespace BFAbsolute.Cert.CellArithmetic

open BFShared BFAbsolute.Tail BFAbsolute.Prefix

/-- The numerical predicate yields an actual instance saving once its cell is
certified. All score and pointwise BF hypotheses are discharged here. -/
theorem RowOK.saving {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I)
    {c : Candidate} (h : RowOK e.band e.index e.regime c) :
    (1 : ℝ) / 100000 < 3 / 2 - ratio I := by
  let a : ℝ := alphaQ e.band e.index e.regime c.rate
  have hgeo := h.1
  dsimp only [GeometryOK] at hgeo
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := hgeo
  have ha' : 0 ≤ a := by dsimp only [a]; exact_mod_cast ha.le
  have hmean : a * (opt I : ℝ) ≤ e.meanScore := h.scoreMean e hk
  apply h.saving_of_scaled_score e hk
  · exact e.scaled_actual_bill ha' hmean
  · have hv := e.score_variance hk ha' hmean
    simpa only [castScoreVariance, castCore, nQ_eq, scoreVarianceUpper] using hv

/-- Kernel-certified arithmetic for all four bands, all 1000 density cells and
all six regimes. An inhabitant—not a script exit status—is needed to discharge
this single finite hypothesis. -/
def AllRowsOK : Prop := ∀ (b : DeficitBand) (i : Fin 1000) (z : Regime), ∃ c : Candidate, RowOK b i z c

/-- Frozen 149-box conclusion conditional only on the remaining finite table.
All stochastic and deterministic instance reductions are already proved. -/
theorem up_from_149_of_certified_rows (all : AllRowsOK) (k : ℕ) (hk : 149 ≤ k) :
    Up k ≤ (149999 / 100000 : ℝ) := by
  apply up_le (by omega)
  intro I hI
  have hopt : 149 ≤ opt I := hI ▸ hk
  by_cases hn : deficit I < (17 / 1000 : ℝ) * (opt I : ℝ)
  · obtain ⟨e⟩ := cell_cover I hn
    obtain ⟨c, h⟩ := all e.band e.index e.regime
    linarith only [h.saving e hopt]
  · exact far_ratio_from_149 I hopt (le_of_not_gt hn)

/-- Actual instances in the fully checked representative cell have the stated
strict saving; no geometry, swap or probability premise is left. -/
theorem instance_saving_a01_108_r3 {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I)
    (hb : e.band = .a01) (hi : e.index = 108) (hz : e.regime = .r3) :
    (1 : ℝ) / 100000 < 3 / 2 - ratio I := by
  have h : RowOK e.band e.index e.regime a01_108_r3 := by
    rw [hb, hi, hz]
    exact replay_a01_108_r3
  exact h.saving e hk

end BFAbsolute.Cert.CellArithmetic
