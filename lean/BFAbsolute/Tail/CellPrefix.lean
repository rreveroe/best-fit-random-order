import BFAbsolute.Prefix.Drift
import BFAbsolute.Tail.PrefixSquares
import BFAbsolute.Tail.Cover

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

private theorem rowDebit_zero {α : Type*} (S : Finset α) (a : α → ℝ) (i : α) (hi : i ∈ S) :
    rowDebit S a 0 i = 0 := by
  have h := rowDebit_sum S a (d := 0) le_rfl
  have hmass : 0 ≤ ∑ j ∈ S, Prefix.posPart (a j) := Finset.sum_nonneg fun _ _ => le_max_right _ _
  rw [min_eq_right hmass] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => rowDebit_nonneg S a le_rfl j)).mp h i hi

/-- The price-free cell cost. `ν` bounds the non-triple fraction, `tlo` a
lower bound on twice the high-triple fraction (zero for a clamped cell). -/
noncomputable def freePrefixCost (ν tlo : ℝ) : ℝ := 7 / 12 + ν / 6 - 2 / 9 * tlo

/-- ABS-T-PREFIX: a cell's unconditional prefix estimate. The hypotheses are
about one actual offline packing, not about any revealed prefix or guard. -/
theorem cell_prefix (I : Instance) (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1)
    (T H : Finset (Fin (opt I))) (hHT : H ⊆ T)
    (hT : ∀ j ∈ T, (∑ i ∈ optRow f j, price (1 / 4) (I.size i)) = 3 / 2 ∧ ∀ i ∈ optRow f j, I.size i ≤ 1 / 2)
    (hH : ∀ j ∈ H, 2 ≤ ∑ i ∈ optRow f j, highUnit (I.size i)) {p ν tlo : ℝ}
    (hq : (opt I : ℝ) - (T.card : ℝ) ≤ (opt I : ℝ) * ν)
    (hst : (opt I : ℝ) * tlo ≤ 2 * (H.card : ℝ))
    (hp : 0 ≤ p) (hp' : p ≤ 3 / 100) (hbudget : p * (opt I : ℝ) ≤ deficit I) :
    permMean I (clipped I p) ≤ (freePrefixCost ν tlo / 3 + p / 6) / (1 / 3 - 2 * p) := by
  classical
  let q (j : Fin (opt I)) := (1 / 4 : ℝ) - (if j ∈ T then 1 / 18 else 0) - (if j ∈ H then 4 / 27 else 0)
  have hraw (j : Fin (opt I)) : (∑ i ∈ optRow f j, raw I i ^ 2) ≤ q j + rowDeficit I f j / 6 := by
    by_cases ht : j ∈ T
    · obtain ⟨hP, hM⟩ := hT j ht
      have h0 : rowDeficit I f j = 0 := sub_eq_zero.mpr hP.symm
      rw [h0, zero_div, add_zero]
      have hs := full_medium_row_squares (optRow f j) I.size (fun i _ => I.size_pos i) hM (hf j) hP
      by_cases hh : j ∈ H
      · have he : q j = 5 / 108 := by dsimp only [q]; rw [if_pos ht, if_pos hh]; norm_num
        exact he.symm ▸ hs.2 (hH j hh)
      · have he : q j = 7 / 36 := by dsimp only [q]; rw [if_pos ht, if_neg hh]; norm_num
        exact he.symm ▸ hs.1
    · have hh : j ∉ H := fun h => ht (hHT h)
      have he : q j = 1 / 4 := by simp [q, ht, hh]
      rw [he]
      exact quarter_raw_row_squares (optRow f j) I.size (fun i _ => I.size_pos i) (fun i _ => I.size_le_one i) (hf j)
  have hfill (j : Fin (opt I)) :
      (∑ i ∈ optRow f j, (raw I i - rowDebit (optRow f j) (raw I) (rowDeficit I f j) i) ^ 2) ≤ q j := by
    by_cases ht : j ∈ T
    · have h0 : rowDeficit I f j = 0 := sub_eq_zero.mpr (hT j ht).1.symm
      rw [h0]
      have he : (∑ i ∈ optRow f j, (raw I i - rowDebit (optRow f j) (raw I) 0 i) ^ 2) = ∑ i ∈ optRow f j, raw I i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [rowDebit_zero _ _ _ hi, sub_zero]
      rw [he]
      simpa only [h0, zero_div, add_zero] using hraw j
    · have hh : j ∉ H := fun h => ht (hHT h)
      have he : q j = 1 / 4 := by simp [q, ht, hh]
      rw [he]
      exact quarter_filled_row_squares (optRow f j) I.size (fun i _ => I.size_pos i) (hf j)
  have hQ : (∑ j, q j) ≤ (opt I : ℝ) * (freePrefixCost ν tlo / 3) := by
    have hcount (V : Finset (Fin (opt I))) (c : ℝ) :
        (∑ j : Fin (opt I), if j ∈ V then c else 0) = (V.card : ℝ) * c := by
      rw [← Finset.sum_filter]
      have hv : (Finset.univ.filter fun j : Fin (opt I) => j ∈ V) = V := by ext j; simp
      rw [hv, Finset.sum_const, nsmul_eq_mul]
    dsimp only [q, freePrefixCost]
    simp only [Finset.sum_sub_distrib, hcount, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    nlinarith only [hq, hst]
  obtain ⟨e⟩ := square_envelope_of_rows I f hf q hraw hfill
  let env : SquareEnvelope I ((opt I : ℝ) * (freePrefixCost ν tlo / 3)) :=
    ⟨e.debit, e.nonneg, e.sum_le, e.raw_le.trans (add_le_add_right hQ _), e.filled_le.trans hQ⟩
  exact clipped_drift_of_envelope I env hp hp' hbudget

noncomputable def cellUpper (i : Fin 1000) : ℝ := ((i.val : ℝ) + 1) / 1000

def clampedRegime (z : Regime) : Prop := z = .r4 ∨ z = .r7

noncomputable def cellTripleLower (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ := by
  classical
  exact if clampedRegime z then 0 else max (1 - 2 * b.cap - cellUpper i) 0

noncomputable def bandPrefixCost (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ :=
  (freePrefixCost (cellUpper i + 2 * b.cap) (cellTripleLower b i z) / 3 + b.pay / 6) /
    (1 / 3 - 2 * b.pay)

/-- The actual bands use their lower endpoints for pay and upper endpoints for
inventory. The high-row counting condition is needed only when not clamped. -/
theorem cell_prefix_from_band (I : Instance) (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1)
    (T H : Finset (Fin (opt I))) (hHT : H ⊆ T)
    (hT : ∀ j ∈ T, (∑ i ∈ optRow f j, price (1 / 4) (I.size i)) = 3 / 2 ∧ ∀ i ∈ optRow f j, I.size i ≤ 1 / 2)
    (hH : ∀ j ∈ H, 2 ≤ ∑ i ∈ optRow f j, highUnit (I.size i))
    (b : DeficitBand) (i : Fin 1000) (z : Regime) (L : ℕ)
    (hA₀ : b.pay * (opt I : ℝ) ≤ deficit I) (hA₁ : deficit I ≤ b.cap * (opt I : ℝ))
    (hL : (L : ℝ) ≤ cellUpper i * (opt I : ℝ))
    (hfull : (opt I : ℝ) - 2 * deficit I ≤ (L : ℝ) + (T.card : ℝ))
    (hhigh : ¬ clampedRegime z → T.card ≤ 2 * H.card) :
    permMean I (clipped I b.pay) ≤ bandPrefixCost b i z := by
  have h₀ : 0 ≤ b.pay := by cases b <;> norm_num [DeficitBand.pay, DeficitBand.ends]
  have h₁ : b.pay ≤ 3 / 100 := by cases b <;> norm_num [DeficitBand.pay, DeficitBand.ends]
  have hq : (opt I : ℝ) - (T.card : ℝ) ≤ (opt I : ℝ) * (cellUpper i + 2 * b.cap) := by
    nlinarith only [hfull, hL, hA₁]
  have ht : (opt I : ℝ) * cellTripleLower b i z ≤ 2 * (H.card : ℝ) := by
    unfold cellTripleLower
    split_ifs with hz
    · rw [mul_zero]
      positivity
    · have hr : (T.card : ℝ) ≤ 2 * (H.card : ℝ) := by exact_mod_cast hhigh hz
      have hp : (opt I : ℝ) * (1 - 2 * b.cap - cellUpper i) ≤ 2 * (H.card : ℝ) := by
        nlinarith only [hfull, hL, hA₁, hr]
      rcases le_total (1 - 2 * b.cap - cellUpper i) 0 with h | h
      · rw [max_eq_right h, mul_zero]
        positivity
      · rwa [max_eq_left h]
  exact cell_prefix I f hf T H hHT hT hH hq ht h₀ h₁ hA₀

end BFAbsolute.Tail
