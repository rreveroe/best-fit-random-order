import BFAbsolute.Tail.StockCounts
import BFAbsolute.Tail.CellPrefix

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

/-- Lower endpoint of the LT density interval. `cellUpper` is its upper endpoint. -/
def cellLower (i : Fin 1000) : ℝ := (i.val : ℝ) / 1000

def coreLower (b : DeficitBand) (i : Fin 1000) : ℝ :=
  max (2 * (1 - 2 * b.cap)) (3 * (1 - 2 * b.cap) - cellUpper i)

def coreUpper (i : Fin 1000) : ℝ := 3 - cellLower i

def largeUpper (b : DeficitBand) (i : Fin 1000) : ℝ := min 1 (cellUpper i + 2 * b.cap)

def tripleLower (b : DeficitBand) (i : Fin 1000) : ℝ := max (1 - 2 * b.cap - cellUpper i) 0

/-- A near-full-price packing really belongs to a certificate cell. No numeric
checking or probabilistic bound is a field of this witness. -/
structure NearCell (I : Instance) where
  assignment : Assignment I
  feasible : ∀ j, rowLoad I assignment j ≤ 1
  stock : Stock I assignment
  band : DeficitBand
  index : Fin 1000
  regime : Regime
  pay_ok : band.pay * (opt I : ℝ) ≤ deficit I
  cap_ok : deficit I < band.cap * (opt I : ℝ)
  density_lo : cellLower index * (opt I : ℝ) ≤ ((ltRows assignment).card : ℝ)
  density_hi : ((ltRows assignment).card : ℝ) ≤ cellUpper index * (opt I : ℝ)
  threshold_ok : regime.valid stock.m (1 - stock.u)

/-- ABS-T-COVER: every near price instance has a cell and physically defined
label stocks. The given packing is selected before the shuffle. -/
theorem cell_cover (I : Instance) (hn : deficit I < (17 / 1000 : ℝ) * (opt I : ℝ)) : Nonempty (NearCell I) := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  let s := fixed_stocks I f hf
  let k : ℝ := opt I
  have hk : 0 < k := by
    change (0 : ℝ) < (opt I : ℝ)
    exact_mod_cast (opt_spec I).1
  have hnonneg : 0 ≤ deficit I / k := div_nonneg (deficit_nonneg I) hk.le
  have hnear : deficit I / k < 17 / 1000 := (div_lt_iff₀ hk).mpr hn
  obtain ⟨b, hb, hb'⟩ := (deficit_band_cover hnonneg).resolve_left (not_le_of_gt hnear)
  have h0 : 0 ≤ ((ltRows f).card : ℝ) / k := by positivity
  have hh : ((ltRows f).card : ℝ) ≤ k := by
    change ((ltRows f).card : ℝ) ≤ (opt I : ℝ)
    exact_mod_cast lt_count_le_opt f
  have h1 : ((ltRows f).card : ℝ) / k ≤ 1 := (div_le_one hk).mpr hh
  obtain ⟨i, hi, hi'⟩ := density_cover h0 h1
  obtain ⟨z, hz⟩ := regime_cover s.triples.m_bounds.1
  exact ⟨⟨f, hf, s, b, i, z, (le_div_iff₀ hk).mp hb, (div_lt_iff₀ hk).mp hb',
    (le_div_iff₀ hk).mp hi, (div_le_iff₀ hk).mp hi', hz⟩⟩

namespace NearCell

variable {I : Instance} (e : NearCell I)

theorem core_lower : coreLower e.band e.index * (opt I : ℝ) ≤ ((coreLabels I).card : ℝ) := by
  have hf := full_stock_rows e.assignment e.feasible
  have hp := (stock_population_counts e.assignment e.feasible).1
  have hp' : (2 : ℝ) * (ltRows e.assignment).card + 3 * (tttRows e.assignment).card ≤ ((coreLabels I).card : ℝ) := by exact_mod_cast hp
  have hnon : 0 ≤ ((tttRows e.assignment).card : ℝ) := Nat.cast_nonneg _
  rw [coreLower, max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact max_le (by nlinarith only [hp', hf, e.cap_ok, hnon]) (by nlinarith only [hp', hf, e.cap_ok, e.density_hi])

theorem core_upper : ((coreLabels I).card : ℝ) ≤ coreUpper e.index * (opt I : ℝ) := by
  have h := (stock_population_counts e.assignment e.feasible).2.1
  have h' : ((coreLabels I).card : ℝ) + (ltRows e.assignment).card ≤ 3 * (opt I : ℝ) := by exact_mod_cast h
  unfold coreUpper
  nlinarith only [h', e.density_lo]

theorem large_upper : ((largeLabels I).card : ℝ) ≤ largeUpper e.band e.index * (opt I : ℝ) := by
  have hf := full_stock_rows e.assignment e.feasible
  have h := (stock_population_counts e.assignment e.feasible).2.2
  have h' : ((largeLabels I).card : ℝ) + (tttRows e.assignment).card ≤ (opt I : ℝ) := by exact_mod_cast h
  have h0 : 0 ≤ ((tttRows e.assignment).card : ℝ) := Nat.cast_nonneg _
  rw [largeUpper, min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min (by linarith only [h', h0]) (by nlinarith only [h', hf, e.cap_ok, e.density_hi])

theorem triple_lower : tripleLower e.band e.index * (opt I : ℝ) ≤ ((tttRows e.assignment).card : ℝ) := by
  rw [tripleLower, max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  have hf := full_stock_rows e.assignment e.feasible
  exact max_le (by nlinarith only [hf, e.cap_ok, e.density_hi]) (by simp)

theorem core_lower_pos : 0 < coreLower e.band e.index := by
  have hcap : e.band.cap ≤ 17 / 1000 := by cases e.band <;> norm_num [DeficitBand.cap, DeficitBand.ends]
  have h : 0 < 2 * (1 - 2 * e.band.cap) := by linarith only [hcap]
  exact h.trans_le (le_max_left _ _)

include e in
theorem core_card_pos : 0 < (coreLabels I).card := by
  have hk : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
  have h := (mul_pos e.core_lower_pos hk).trans_le e.core_lower
  exact_mod_cast h

theorem not_clamped_m (hz : ¬ clampedRegime e.regime) : 1 / 3 < e.stock.m := by
  have h := e.threshold_ok
  cases he : e.regime <;> simp only [he, Regime.valid] at h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1
  · exact (hz (Or.inl he)).elim
  · exact (hz (Or.inr he)).elim

theorem prefix_le : permMean I (clipped I e.band.pay) ≤ bandPrefixCost e.band e.index e.regime :=
  cell_prefix_from_band I e.assignment e.feasible _ e.stock.highTripleRows e.stock.highTripleRows_sub
    (ttt_row_prefix_contract e.assignment) (fun _ => e.stock.highTripleRows_two_high) e.band e.index e.regime
    _ e.pay_ok e.cap_ok.le e.density_hi (full_stock_rows e.assignment e.feasible)
    (fun hz => e.stock.highTripleRows_count (e.not_clamped_m hz))

theorem exists_highMedium : ∃ H : Finset (Label I),
    (∀ a ∈ H, Medium (I.size a) ∧ 1 / 3 < I.size a) ∧
    (clampedRegime e.regime → H.card = 0) ∧
    (¬clampedRegime e.regime → H.card = (tttRows e.assignment).card) := by
  classical
  by_cases hz : clampedRegime e.regime
  · exact ⟨∅, by simp, fun _ => rfl, fun h => (h hz).elim⟩
  · obtain ⟨H, hc, hs⟩ := e.stock.highMedium_exists (e.not_clamped_m hz)
    exact ⟨H, hs, fun h => (hz h).elim, fun _ => hc⟩

end NearCell

/-- The fixed-cell prefix bound is available for each real near-price instance. -/
theorem near_instance_prefix (I : Instance) (hn : deficit I < (17 / 1000 : ℝ) * (opt I : ℝ)) :
    ∃ e : NearCell I, permMean I (clipped I e.band.pay) ≤ bandPrefixCost e.band e.index e.regime := by
  obtain ⟨e⟩ := cell_cover I hn
  exact ⟨e, e.prefix_le⟩

end

end BFAbsolute.Tail
