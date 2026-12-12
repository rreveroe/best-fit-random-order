import BFAbsolute.Head.QuarterPrefix
import BFAbsolute.Head.PrefixPadding
import BFAbsolute.Prefix.Augment

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
open scoped BigOperators

/-- One row of a fixed optimal assignment with separate additional volume,
its debit, and unused debit put on a second virtual coordinate. -/
structure QuarterRow (I : Instance) (pack : Label I → Fin (opt I)) (j : Fin (opt I)) where
  debit : Label I → ℝ
  debitFill : ℝ
  unpaid : ℝ
  debit_nonneg : ∀ i, 0 ≤ debit i
  debitFill_nonneg : 0 ≤ debitFill
  debitFill_le : debitFill ≤ (4 / 3 : ℝ) * (1 - rowLoad I pack j)
  unpaid_nonneg : 0 ≤ unpaid
  unpaid_le : unpaid ≤ 1 / 6
  pays : (∑ i ∈ optRow pack j, debit i) + debitFill + unpaid = rowDeficit I pack j
  total : (∑ i ∈ optRow pack j, (raw I i - debit i)) +
    ((4 / 3 : ℝ) * (1 - rowLoad I pack j) - debitFill) - unpaid = -(1 / 6 : ℝ)
  lower : ∀ i ∈ optRow pack j, -(1 / 3 : ℝ) ≤ raw I i - debit i
  positive : (∑ i ∈ optRow pack j, BFAbsolute.Prefix.posPart (raw I i - debit i)) +
    ((4 / 3 : ℝ) * (1 - rowLoad I pack j) - debitFill) ≤ 1 / 3

private theorem rows_exist (I : Instance) (pack : Label I → Fin (opt I))
    (hpack : ∀ j, rowLoad I pack j ≤ 1) (j : Fin (opt I)) : Nonempty (QuarterRow I pack j) := by
  obtain ⟨d, a, u, hd, ha, haf, hu, huf, hs, ht, hl, hp⟩ :=
    quarter_filled_prefix_bounds (optRow pack j) I.size (fun i _ => I.size_pos i) (hpack j)
  exact ⟨⟨d, a, u, hd, ha, haf, hu, huf, hs, ht, hl, hp⟩⟩

structure QuarterDeck (I : Instance) where
  pack : Label I → Fin (opt I)
  feasible : ∀ j, rowLoad I pack j ≤ 1
  rows : ∀ j, QuarterRow I pack j

theorem quarter_deck_exists (I : Instance) : Nonempty (QuarterDeck I) := by
  classical
  obtain ⟨pack, hp⟩ := (opt_spec I).2.1
  exact ⟨⟨pack, hp, fun j => Classical.choice (rows_exist I pack hp j)⟩⟩

noncomputable section

variable {I : Instance} (Q : QuarterDeck I)

/-- Real labels use exactly the debit of their assigned row. Virtual labels
are in two copies of the row set, once for fill and once for unused debit. -/
def QuarterDeck.debits : Fin (I.n + (opt I + opt I)) → ℝ :=
  Fin.addCases (fun i => (Q.rows (Q.pack i)).debit i)
    (Fin.addCases (fun j => (Q.rows j).debitFill) (fun j => (Q.rows j).unpaid))

def QuarterDeck.fills : Fin (I.n + (opt I + opt I)) → ℝ :=
  Fin.addCases (fun _ => 0)
    (Fin.addCases (fun j => (4 / 3 : ℝ) * (1 - rowLoad I Q.pack j)) (fun _ => 0))

theorem QuarterDeck.debits_nonneg : ∀ i, 0 ≤ Q.debits i := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [debits, Fin.addCases_left] using (Q.rows (Q.pack i)).debit_nonneg i
  | right i =>
    induction i using Fin.addCases with
    | left j => simpa only [debits, Fin.addCases_right, Fin.addCases_left] using (Q.rows j).debitFill_nonneg
    | right j => simpa only [debits, Fin.addCases_right] using (Q.rows j).unpaid_nonneg

theorem QuarterDeck.fills_nonneg : ∀ i, 0 ≤ Q.fills i := by
  intro i
  induction i using Fin.addCases with
  | left i => simp [fills]
  | right i =>
    induction i using Fin.addCases with
    | left j =>
      simpa only [fills, Fin.addCases_right, Fin.addCases_left] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (sub_nonneg.mpr (Q.feasible j))
    | right j => simp only [fills, Fin.addCases_right, le_rfl]

theorem QuarterDeck.debits_sum : ∑ i, Q.debits i = deficit I := by
  classical
  let d (i : Label I) := (Q.rows (Q.pack i)).debit i
  have hd : (∑ j, ∑ i ∈ optRow Q.pack j, (Q.rows j).debit i) = ∑ i, d i := by
    rw [← Finset.sum_fiberwise Finset.univ Q.pack d]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    have he : Q.pack i = j := (Finset.mem_filter.mp hi).2
    dsimp only [d]
    rw [← he]
  have hprices : (∑ j, ∑ i ∈ optRow Q.pack j, price (1 / 4) (I.size i)) = totalPrice I (1 / 4) :=
    Finset.sum_fiberwise Finset.univ Q.pack _
  have hbudget : ∑ j, rowDeficit I Q.pack j = deficit I := by
    unfold rowDeficit deficit
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      hprices, mul_comm ((opt I : ℝ))]
  calc
    _ = (∑ i, d i) + ((∑ j, (Q.rows j).debitFill) + ∑ j, (Q.rows j).unpaid) := by
      simp only [debits, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, d]
    _ = ∑ j, ((∑ i ∈ optRow Q.pack j, (Q.rows j).debit i) + (Q.rows j).debitFill + (Q.rows j).unpaid) := by
      simp only [Finset.sum_add_distrib, hd, add_assoc]
    _ = ∑ j, rowDeficit I Q.pack j := Finset.sum_congr rfl fun j _ => (Q.rows j).pays
    _ = _ := hbudget

/-- Exact comparison inputs built from one actual optimal assignment. The
only remaining numerical operand is the padded shuffled peak. -/
theorem QuarterDeck.top_bill (C : ℕ) (hC : 1 + (3 / 2 : ℝ) * (opt I : ℝ) < (C : ℝ))
    (hB : ∀ π, bins I π ≤ C) (u : ℝ) (hu : u < 6 * (C : ℝ) - 9 * (opt I : ℝ) - 5) :
    expectedBins I ≤ (C : ℝ) - 1 +
      (𝔼 σ : Equiv.Perm (Fin (I.n + (opt I + opt I))),
        max (6 * peak (wordStep (fun j => liftIncrement (raw I) Q.debits (σ j) + Q.fills (σ j)))
          (I.n + (opt I + opt I)) - u) 0) / (6 * (C : ℝ) - 9 * (opt I : ℝ) - 5 - u) :=
  expected_quarter_top_le_of_padded I C hC hB u hu _ Q.debits Q.fills
    Q.debits_nonneg Q.fills_nonneg Q.debits_sum.le

end

end BFAbsolute.Head
