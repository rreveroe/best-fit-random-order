import BFAbsolute.Tail.StockFrequencies
import BFAbsolute.Tail.PermutationMoments

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

/-- Exactly these masks have a partner cap strictly below one third. -/
def usesHighLarge : Regime → Bool
  | .r2 | .r3 | .r7 => true
  | _ => false

def highLargeLower (i : Fin 1000) (z : Regime) : ℝ := if usesHighLarge z then (3 / 5) * cellLower i else 0

def signedNumerator (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ :=
  largeUpper b i - (4 / 3) * highLargeLower i z - (2 / 3) * cellTripleLower b i z

def squareNumerator (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ :=
  largeUpper b i - (8 / 9) * highLargeLower i z

def signedMeanUpper (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ :=
  let q := signedNumerator b i z
  1 + q / (if 0 ≤ q then coreLower b i else coreUpper i)

def signedSecondUpper (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℝ := by
  classical
  exact squareNumerator b i z / coreLower b i + if clampedRegime z then 0 else 4 / 27

namespace NearCell

variable {I : Instance} (e : NearCell I)

abbrev Core : Type := ↥(coreLabels I)

def volumeLarge : Finset (Label I) := if usesHighLarge e.regime then e.stock.highLarge else ∅

theorem volumeLarge_sub : e.volumeLarge ⊆ largeLabels I := by
  intro a ha
  unfold volumeLarge at ha
  split_ifs at ha
  · exact mem_rowLarge.mpr ⟨Finset.mem_univ _, (e.stock.highLarge_size ha).1⟩
  · exact (Finset.notMem_empty _ ha).elim

theorem volumeLarge_strict {a : Label I} (ha : a ∈ e.volumeLarge) : 2 / 3 < I.size a := by
  unfold volumeLarge at ha
  split_ifs at ha with hz
  · apply e.highLarge_geometry _ ha
    cases he : e.regime <;> simp_all [usesHighLarge]
  · exact (Finset.notMem_empty _ ha).elim

theorem volumeLarge_count : highLargeLower e.index e.regime * (opt I : ℝ) ≤ (e.volumeLarge.card : ℝ) := by
  unfold highLargeLower volumeLarge
  split_ifs
  · linarith only [e.density_lo, e.stock.highLarge_count]
  · simp

def volumeMedium : Finset (Label I) := Classical.choose e.exists_highMedium

theorem volumeMedium_size {a : Label I} (ha : a ∈ e.volumeMedium) : Medium (I.size a) ∧ 1 / 3 < I.size a :=
  (Classical.choose_spec e.exists_highMedium).1 a ha

theorem volumeMedium_card :
    (clampedRegime e.regime → e.volumeMedium.card = 0) ∧
    (¬ clampedRegime e.regime → e.volumeMedium.card = (tttRows e.assignment).card) :=
  (Classical.choose_spec e.exists_highMedium).2

theorem volumeMedium_count : cellTripleLower e.band e.index e.regime * (opt I : ℝ) ≤ (e.volumeMedium.card : ℝ) := by
  unfold cellTripleLower
  split_ifs with hz
  · simp [e.volumeMedium_card.1 hz]
  · rw [e.volumeMedium_card.2 hz]
    exact e.triple_lower

private theorem large_sub_core (J : Instance) : largeLabels J ⊆ coreLabels J := by
  intro a ha
  have h := (mem_rowLarge.mp ha).2
  exact mem_rowCore.mpr ⟨Finset.mem_univ _, (by norm_num : (1 : ℝ) / 4 < 1 / 2).trans h⟩

private theorem volumeMedium_sub_core : e.volumeMedium ⊆ coreLabels I := by
  intro a ha
  exact mem_rowCore.mpr ⟨Finset.mem_univ _, (e.volumeMedium_size ha).1.1⟩

private theorem volumeMedium_disjoint : Disjoint e.volumeMedium (largeLabels I) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (not_lt_of_ge (e.volumeMedium_size ha).1.2) (mem_rowLarge.mp hb).2

private def markSum (S : Finset (Label I)) (a : Core (I := I)) : ℝ := if a.val ∈ S then 1 else 0

private theorem sum_markSum {S : Finset (Label I)} (hS : S ⊆ coreLabels I) :
    (∑ a : Core (I := I), markSum S a) = (S.card : ℝ) := by
  let T := (Finset.univ : Finset (Core (I := I))).filter fun a => a.val ∈ S
  have h : T.image Subtype.val = S := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (Finset.mem_filter.mp hb).2
    · intro ha
      exact ⟨⟨a, hS ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have h' : T.card = S.card := (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card h)
  unfold markSum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change _ = (S.card : ℝ)
  simpa only [mul_one] using congrArg (fun n : ℕ => (n : ℝ)) h'

def correction (a : Core (I := I)) : ℝ :=
  markSum (largeLabels I) a - (4 / 3) * markSum e.volumeLarge a - (2 / 3) * markSum e.volumeMedium a

def coreWeight (a : Core (I := I)) : ℝ := 1 + e.correction a

private theorem correction_cases (a : Core (I := I)) :
    e.correction a = 1 ∨ e.correction a = -1 / 3 ∨ e.correction a = -2 / 3 ∨ e.correction a = 0 := by
  by_cases hm : a.val ∈ e.volumeMedium
  · have hn := Finset.disjoint_left.mp e.volumeMedium_disjoint hm
    have hl : a.val ∉ e.volumeLarge := fun h => hn (e.volumeLarge_sub h)
    exact Or.inr (Or.inr (Or.inl (by norm_num [correction, markSum, hm, hn, hl])))
  · by_cases hl : a.val ∈ e.volumeLarge
    · have hb := e.volumeLarge_sub hl
      exact Or.inr (Or.inl (by norm_num [correction, markSum, hm, hl, hb]))
    · by_cases hb : a.val ∈ largeLabels I
      · exact Or.inl (by norm_num [correction, markSum, hm, hl, hb])
      · exact Or.inr (Or.inr (Or.inr (by norm_num [correction, markSum, hm, hl, hb])))

theorem coreWeight_pos (a : Core (I := I)) : 0 < e.coreWeight a := by
  unfold coreWeight
  rcases e.correction_cases a with h | h | h | h <;> rw [h] <;> norm_num

private theorem correction_sq (a : Core (I := I)) :
    e.correction a ^ 2 = markSum (largeLabels I) a - (8 / 9) * markSum e.volumeLarge a + (4 / 9) * markSum e.volumeMedium a := by
  by_cases hm : a.val ∈ e.volumeMedium
  · have hn := Finset.disjoint_left.mp e.volumeMedium_disjoint hm
    have hl : a.val ∉ e.volumeLarge := fun h => hn (e.volumeLarge_sub h)
    norm_num [correction, markSum, hm, hn, hl]
  · by_cases hl : a.val ∈ e.volumeLarge
    · have hb := e.volumeLarge_sub hl
      norm_num [correction, markSum, hm, hl, hb]
    · by_cases hb : a.val ∈ largeLabels I <;> norm_num [correction, markSum, hm, hl, hb]

theorem correction_sum_le : (∑ a : Core (I := I), e.correction a) ≤ signedNumerator e.band e.index e.regime * (opt I : ℝ) := by
  unfold correction signedNumerator
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_markSum (large_sub_core I),
    sum_markSum (e.volumeLarge_sub.trans (large_sub_core I)), sum_markSum e.volumeMedium_sub_core]
  linarith only [e.large_upper, e.volumeLarge_count, e.volumeMedium_count,
    show (largeUpper e.band e.index - 4 / 3 * highLargeLower e.index e.regime - 2 / 3 * cellTripleLower e.band e.index e.regime) * (opt I : ℝ) =
      largeUpper e.band e.index * (opt I : ℝ) - 4 / 3 * (highLargeLower e.index e.regime * (opt I : ℝ)) -
        2 / 3 * (cellTripleLower e.band e.index e.regime * (opt I : ℝ)) by ring]

/-- Bounding a signed mean uses the lower divisor for a nonnegative upper
numerator and the upper divisor for a negative one. -/
theorem coreWeight_mean_le : popMean e.coreWeight ≤ signedMeanUpper e.band e.index e.regime := by
  let N : ℝ := (coreLabels I).card
  let k : ℝ := opt I
  let diff := signedNumerator e.band e.index e.regime
  have hk : 0 < k := by change (0 : ℝ) < (opt I : ℝ); exact_mod_cast (opt_spec I).1
  have hN : 0 < N := by change (0 : ℝ) < ((coreLabels I).card : ℝ); exact_mod_cast e.core_card_pos
  have hcnt : (Fintype.card (Core (I := I)) : ℝ) = N := by rw [Fintype.card_coe]
  have h : popMean e.coreWeight = 1 + (∑ a : Core (I := I), e.correction a) / N := by
    unfold popMean coreWeight
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, hcnt, mul_one, add_div, div_self hN.ne']
  rw [h]
  change _ ≤ 1 + diff / (if 0 ≤ diff then coreLower e.band e.index else coreUpper e.index)
  apply add_le_add_left
  apply (div_le_iff₀ hN).mpr
  by_cases hsign : 0 ≤ diff
  · rw [if_pos hsign]
    have hd := mul_le_mul_of_nonneg_left e.core_lower (div_nonneg hsign e.core_lower_pos.le)
    have he : diff / coreLower e.band e.index * (coreLower e.band e.index * k) = diff * k := by
      rw [← mul_assoc, div_mul_cancel₀ _ e.core_lower_pos.ne']
    rw [he] at hd
    exact e.correction_sum_le.trans hd
  · rw [if_neg hsign]
    have hd := mul_le_mul_of_nonpos_left e.core_upper (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) e.coreUpper_pos.le)
    have he : diff / coreUpper e.index * (coreUpper e.index * k) = diff * k := by
      rw [← mul_assoc, div_mul_cancel₀ _ e.coreUpper_pos.ne']
    rw [he] at hd
    exact e.correction_sum_le.trans hd

private theorem correction_square_sum :
    (∑ a : Core (I := I), e.correction a ^ 2) = ((largeLabels I).card : ℝ) - (8 / 9) * (e.volumeLarge.card : ℝ) + (4 / 9) * (e.volumeMedium.card : ℝ) := by
  simp only [e.correction_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_markSum (large_sub_core I), sum_markSum (e.volumeLarge_sub.trans (large_sub_core I)),
    sum_markSum e.volumeMedium_sub_core]

theorem correction_second_le : popMean (fun a => e.correction a ^ 2) ≤ signedSecondUpper e.band e.index e.regime := by
  classical
  let N : ℝ := (coreLabels I).card
  let k : ℝ := opt I
  let g := coreLower e.band e.index
  let B := squareNumerator e.band e.index e.regime
  let L : ℝ := (largeLabels I).card
  let H : ℝ := e.volumeLarge.card
  have hN : 0 < N := by change (0 : ℝ) < ((coreLabels I).card : ℝ); exact_mod_cast e.core_card_pos
  have hk : 0 < k := by change (0 : ℝ) < (opt I : ℝ); exact_mod_cast (opt_spec I).1
  have hcnt : (Fintype.card (Core (I := I)) : ℝ) = N := by rw [Fintype.card_coe]
  have hL : L - (8 / 9 : ℝ) * H ≤ B * k := by
    dsimp only [B, squareNumerator]
    rw [sub_mul, mul_assoc]
    linarith only [e.large_upper, e.volumeLarge_count]
  have hB : 0 ≤ B := by
    have hHL : H ≤ L := by
      change (e.volumeLarge.card : ℝ) ≤ ((largeLabels I).card : ℝ)
      exact_mod_cast Finset.card_le_card e.volumeLarge_sub
    have hH : 0 ≤ H := Nat.cast_nonneg _
    have hb : 0 ≤ B * k := (by linarith only [hHL, hH] : 0 ≤ L - (8 / 9 : ℝ) * H).trans hL
    exact nonneg_of_mul_nonneg_left hb hk
  have hlarge : (L - (8 / 9 : ℝ) * H) / N ≤ B / g := by
    have hmul := mul_le_mul_of_nonneg_left e.core_lower (div_nonneg hB e.core_lower_pos.le)
    have he : B / g * (g * k) = B * k := by rw [← mul_assoc, div_mul_cancel₀ _ e.core_lower_pos.ne']
    change B / g * (g * k) ≤ B / g * N at hmul
    rw [he] at hmul
    exact (div_le_iff₀ hN).mpr (hL.trans hmul)
  unfold popMean signedSecondUpper
  rw [Fintype.expect_eq_sum_div_card, hcnt, e.correction_square_sum, add_div]
  change (L - (8 / 9 : ℝ) * H) / N + (4 / 9 : ℝ) * (e.volumeMedium.card : ℝ) / N ≤
    B / g + if clampedRegime e.regime then 0 else 4 / 27
  refine add_le_add hlarge ?_
  split_ifs with hz
  · rw [e.volumeMedium_card.1 hz]
    simp
  · rw [e.volumeMedium_card.2 hz]
    have hpop := (stock_population_counts e.assignment e.feasible).1
    have hpop' : (3 : ℝ) * (tttRows e.assignment).card ≤ N := by
      change (3 : ℝ) * (tttRows e.assignment).card ≤ ((coreLabels I).card : ℝ)
      exact_mod_cast (show 3 * (tttRows e.assignment).card ≤ (coreLabels I).card by omega)
    exact (div_le_iff₀ hN).mpr (by linarith only [hpop'])

theorem coreWeight_var_le : popVar e.coreWeight ≤ signedSecondUpper e.band e.index e.regime := by
  letI : Nonempty (Core (I := I)) := ⟨⟨(Finset.card_pos.mp e.core_card_pos).choose,
    (Finset.card_pos.mp e.core_card_pos).choose_spec⟩⟩
  change popVar (fun a => 1 + e.correction a) ≤ _
  rw [popVar_add_const, popVar_eq]
  exact (sub_le_self _ (sq_nonneg _)).trans e.correction_second_le

end NearCell

end

end BFAbsolute.Tail
