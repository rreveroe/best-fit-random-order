import BFAbsolute.Prefix.Clip

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

/-- The count of full-price rows is forced by the *actual* offline deficit. -/
theorem full_rows_enough (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) :
    let u := fun j => ∑ i : Label I with f i = j, priceUnits (1 / 4) (I.size i)
    let full := Finset.univ.filter (fun j => u j = 3)
    (opt I : ℝ) - 2 * deficit I ≤ (full.card : ℝ) := by
  dsimp only
  let u (j : Fin (opt I)) := ∑ i : Label I with f i = j, priceUnits (1 / 4) (I.size i)
  let full : Finset (Fin (opt I)) := Finset.univ.filter (fun j => u j = 3)
  have hu (j : Fin (opt I)) : u j ≤ 3 := row_units_le_three _ _ _ le_rfl (fun i _ => I.size_pos i) (hf j)
  have hl (j : Fin (opt I)) : u j ≤ (2 : ℕ) + if u j = 3 then 1 else 0 := by
    have h := hu j
    split <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl j)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  have hsum' : (∑ j, u j) ≤ opt I * 2 + full.card := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_one] using hsum
  have hsumR : (↑(∑ j, u j) : ℝ) ≤ (opt I : ℝ) * 2 + full.card := by exact_mod_cast hsum'
  have he : (↑(∑ j, u j) : ℝ) = 2 * totalPrice I (1 / 4) := by
    have hF : ∑ j, u j = ∑ i : Label I, priceUnits (1 / 4) (I.size i) :=
      Finset.sum_fiberwise Finset.univ f (fun i => priceUnits (1 / 4) (I.size i))
    rw [hF]
    simp only [totalPrice, price, Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
    generalize (∑ i : Label I, (priceUnits (1 / 4) (I.size i) : ℝ)) = p
    ring
  rw [he] at hsumR
  change (opt I : ℝ) - 2 * deficit I ≤ (full.card : ℝ)
  unfold deficit
  linarith

inductive DeficitBand where
  | a01 | a14 | a49 | a917
  deriving DecidableEq

def DeficitBand.ends : DeficitBand → ℕ × ℕ
  | .a01 => (0, 1)
  | .a14 => (1, 4)
  | .a49 => (4, 9)
  | .a917 => (9, 17)

/-- Lower endpoint available to pay; the upper endpoint is for adverse inventories. -/
def DeficitBand.pay (b : DeficitBand) : ℝ := (b.ends.1 : ℝ) / 1000

def DeficitBand.cap (b : DeficitBand) : ℝ := (b.ends.2 : ℝ) / 1000

theorem deficit_band_cover {a : ℝ} (ha : 0 ≤ a) :
    17 / 1000 ≤ a ∨ ∃ b : DeficitBand, b.pay ≤ a ∧ a < b.cap := by
  by_cases h1 : a < (1 : ℝ) / 1000
  · exact Or.inr ⟨.a01, by simpa [DeficitBand.pay, DeficitBand.ends] using ha,
      by simpa [DeficitBand.cap, DeficitBand.ends] using h1⟩
  by_cases h4 : a < (4 : ℝ) / 1000
  · exact Or.inr ⟨.a14, by simpa [DeficitBand.pay, DeficitBand.ends] using le_of_not_gt h1,
      by simpa [DeficitBand.cap, DeficitBand.ends] using h4⟩
  by_cases h9 : a < (9 : ℝ) / 1000
  · exact Or.inr ⟨.a49, by simpa [DeficitBand.pay, DeficitBand.ends] using le_of_not_gt h4,
      by simpa [DeficitBand.cap, DeficitBand.ends] using h9⟩
  by_cases h17 : a < (17 : ℝ) / 1000
  · exact Or.inr ⟨.a917, by simpa [DeficitBand.pay, DeficitBand.ends] using le_of_not_gt h9,
      by simpa [DeficitBand.cap, DeficitBand.ends] using h17⟩
  exact Or.inl (le_of_not_gt h17)

theorem density_cover {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    ∃ i : Fin 1000, (i.val : ℝ) / 1000 ≤ d ∧ d ≤ ((i.val : ℝ) + 1) / 1000 := by
  let p (i : ℕ) : Prop := (i : ℝ) / 1000 ≤ d
  let i := Nat.findGreatest p 999
  have hle : i ≤ 999 := Nat.findGreatest_le 999
  have hp0 : p 0 := by simpa [p] using h0
  have hp : p i := Nat.findGreatest_spec (by decide : 0 ≤ 999) hp0
  refine ⟨⟨i, by omega⟩, hp, ?_⟩
  change d ≤ ((i : ℝ) + 1) / 1000
  by_cases he : i = 999
  · rw [he]
    norm_num
    exact h1
  have hl : i + 1 ≤ 999 := by omega
  have hn := Nat.findGreatest_is_greatest (P := p) (show i < i + 1 by omega) hl
  have hv : d < (↑(i + 1) : ℝ) / 1000 := lt_of_not_ge hn
  simpa using hv.le

/-- The numerical regime codes are the same as the six checked masks. -/
inductive Regime where
  | r0 | r1 | r2 | r3 | r4 | r7
  deriving DecidableEq

def Regime.valid (m q : ℝ) : Regime → Prop
  | .r0 => 1 / 3 < m ∧ m ≤ q
  | .r1 => 1 / 3 < m ∧ q < m ∧ 1 / 3 ≤ q
  | .r2 => 1 / 3 < m ∧ q < 1 / 3 ∧ 1 - 2 * m ≤ q
  | .r3 => 1 / 3 < m ∧ q < 1 - 2 * m
  | .r4 => m = 1 / 3 ∧ m ≤ q
  | .r7 => m = 1 / 3 ∧ q < m

theorem regime_cover {m q : ℝ} (hm : 1 / 3 ≤ m) : ∃ z : Regime, z.valid m q := by
  rcases hm.eq_or_lt with he | hl
  · by_cases hq : m ≤ q
    · exact ⟨.r4, he.symm, hq⟩
    · exact ⟨.r7, he.symm, lt_of_not_ge hq⟩
  by_cases hq : m ≤ q
  · exact ⟨.r0, hl, hq⟩
  by_cases hq' : 1 / 3 ≤ q
  · exact ⟨.r1, hl, lt_of_not_ge hq, hq'⟩
  by_cases hq'' : 1 - 2 * m ≤ q
  · exact ⟨.r2, hl, lt_of_not_ge hq', hq''⟩
  exact ⟨.r3, hl, lt_of_not_ge hq''⟩

end

end BFAbsolute.Tail
