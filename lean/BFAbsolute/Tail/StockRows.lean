import BFAbsolute.Tail.Masks
import BFAbsolute.Prefix.Augment
import BFAbsolute.Tail.StockRank
import Mathlib.Tactic.FinCases

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

abbrev Rows (I : Instance) := Fin (opt I)
abbrev Assignment (I : Instance) := Label I → Rows I

def rowLarge (I : Instance) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter (fun i => 1 / 2 < I.size i)

def rowMedium (I : Instance) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter (fun i => 1 / 4 < I.size i ∧ I.size i ≤ 1 / 2)

def rowCore (I : Instance) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter (fun i => 1 / 4 < I.size i)

abbrev coreLabels (I : Instance) : Finset (Label I) := rowCore I Finset.univ
abbrev largeLabels (I : Instance) : Finset (Label I) := rowLarge I Finset.univ

def rowUnits {I : Instance} (f : Assignment I) (j : Rows I) : ℕ :=
  ∑ i ∈ optRow f j, priceUnits (1 / 4) (I.size i)

def fullRows {I : Instance} (f : Assignment I) : Finset (Rows I) :=
  Finset.univ.filter (fun j => rowUnits f j = 3)

def ltRows {I : Instance} (f : Assignment I) : Finset (Rows I) :=
  (fullRows f).filter (fun j => (rowLarge I (optRow f j)).card = 1)

def tttRows {I : Instance} (f : Assignment I) : Finset (Rows I) :=
  fullRows f \ ltRows f

@[simp] theorem mem_optRow {I : Instance} {f : Assignment I} {j : Rows I} {i : Label I} :
    i ∈ optRow f j ↔ f i = j := by simp [optRow]

@[simp] theorem mem_rowLarge {I : Instance} {S : Finset (Label I)} {i : Label I} :
    i ∈ rowLarge I S ↔ i ∈ S ∧ 1 / 2 < I.size i := by simp [rowLarge]

@[simp] theorem mem_rowMedium {I : Instance} {S : Finset (Label I)} {i : Label I} :
    i ∈ rowMedium I S ↔ i ∈ S ∧ Medium (I.size i) := by simp [rowMedium, Medium]

@[simp] theorem mem_rowCore {I : Instance} {S : Finset (Label I)} {i : Label I} :
    i ∈ rowCore I S ↔ i ∈ S ∧ 1 / 4 < I.size i := by simp [rowCore]

theorem full_rows_partition {I : Instance} (f : Assignment I) :
    Disjoint (ltRows f) (tttRows f) ∧ (ltRows f).card + (tttRows f).card = (fullRows f).card := by
  have hs : ltRows f ⊆ fullRows f := Finset.filter_subset _ _
  refine ⟨Finset.disjoint_sdiff, ?_⟩
  rw [tttRows, Finset.card_sdiff_of_subset hs]
  exact Nat.add_sub_of_le (Finset.card_le_card hs)

theorem lt_row_card {I : Instance} (f : Assignment I) (j : ↥(ltRows f)) :
    (rowLarge I (optRow f j.val)).card = 1 ∧ (rowMedium I (optRow f j.val)).card = 1 := by
  obtain ⟨hj, hL⟩ := Finset.mem_filter.mp j.property
  have hu : rowUnits f j.val = 3 := (Finset.mem_filter.mp hj).2
  have h := full_row_types (optRow f j.val) I.size (1 / 4) (by norm_num) hu
  change ((rowLarge I (optRow f j.val)).card = 1 ∧ (rowMedium I (optRow f j.val)).card = 1) ∨
    ((rowLarge I (optRow f j.val)).card = 0 ∧ (rowMedium I (optRow f j.val)).card = 3) at h
  exact h.resolve_right (fun he => by omega)

theorem ttt_row_card {I : Instance} (f : Assignment I) (j : ↥(tttRows f)) :
    (rowLarge I (optRow f j.val)).card = 0 ∧ (rowMedium I (optRow f j.val)).card = 3 := by
  obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp j.property
  have hu : rowUnits f j.val = 3 := (Finset.mem_filter.mp hj).2
  have h := full_row_types (optRow f j.val) I.size (1 / 4) (by norm_num) hu
  change ((rowLarge I (optRow f j.val)).card = 1 ∧ (rowMedium I (optRow f j.val)).card = 1) ∨
    ((rowLarge I (optRow f j.val)).card = 0 ∧ (rowMedium I (optRow f j.val)).card = 3) at h
  exact h.resolve_left (fun he => hn (Finset.mem_filter.mpr ⟨hj, he.1⟩))

private theorem price_of_units_eq_three (I : Instance) (S : Finset (Label I))
    (h : ∑ i ∈ S, priceUnits (1 / 4) (I.size i) = 3) :
    ∑ i ∈ S, price (1 / 4) (I.size i) = 3 / 2 := by
  rw [show (∑ i ∈ S, price (1 / 4) (I.size i)) = (↑(∑ i ∈ S, priceUnits (1 / 4) (I.size i)) : ℝ) / 2 by
    simp only [price, div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]]
  rw [h]
  norm_num

theorem ttt_row_prefix_contract {I : Instance} (f : Assignment I) (j : Rows I) (hj : j ∈ tttRows f) :
    (∑ i ∈ optRow f j, price (1 / 4) (I.size i)) = 3 / 2 ∧ ∀ i ∈ optRow f j, I.size i ≤ 1 / 2 := by
  have h := ttt_row_card f ⟨j, hj⟩
  have he := Finset.card_eq_zero.mp h.1
  refine ⟨price_of_units_eq_three I _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2, ?_⟩
  intro i hi
  by_contra! hs
  have hm : i ∈ rowLarge I (optRow f j) := mem_rowLarge.mpr ⟨hi, hs⟩
  rw [he] at hm
  exact Finset.notMem_empty i hm

structure PairLabels (I : Instance) (f : Assignment I) (j : Rows I) where
  big : Label I
  mate : Label I
  big_row : f big = j
  mate_row : f mate = j
  big_size : 1 / 2 < I.size big
  mate_size : Medium (I.size mate)
  total_le : I.size big + I.size mate ≤ 1

structure TripleLabels (I : Instance) (f : Assignment I) (j : Rows I) where
  lo : Label I
  mid : Label I
  hi : Label I
  lo_row : f lo = j
  mid_row : f mid = j
  hi_row : f hi = j
  lo_mid : lo ≠ mid
  lo_hi : lo ≠ hi
  mid_hi : mid ≠ hi
  lo_size : Medium (I.size lo)
  mid_size : Medium (I.size mid)
  hi_size : Medium (I.size hi)
  le_first : I.size lo ≤ I.size mid
  le_last : I.size mid ≤ I.size hi
  total_le : I.size lo + I.size mid + I.size hi ≤ 1

theorem pair_labels {I : Instance} (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1)
    (j : ↥(ltRows f)) : Nonempty (PairLabels I f j.val) := by
  classical
  obtain ⟨hl, hm⟩ := lt_row_card f j
  obtain ⟨l, he₁⟩ := Finset.card_eq_one.mp hl
  obtain ⟨m, he₂⟩ := Finset.card_eq_one.mp hm
  have hlmem : l ∈ rowLarge I (optRow f j.val) := by rw [he₁]; simp
  have hmmem : m ∈ rowMedium I (optRow f j.val) := by rw [he₂]; simp
  obtain ⟨hlrow, hls⟩ := mem_rowLarge.mp hlmem
  obtain ⟨hmrow, hms⟩ := mem_rowMedium.mp hmmem
  have hne : l ≠ m := by rintro rfl; exact (not_lt_of_ge hms.2) hls
  have hsubset : ({l, m} : Finset (Label I)) ⊆ optRow f j.val := by simp [Finset.insert_subset_iff, hlrow, hmrow]
  have hv := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsubset (fun i _ _ => (I.size_pos i).le)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hv
  exact ⟨⟨l, m, mem_optRow.mp hlrow, mem_optRow.mp hmrow, hls, hms, hv.trans (hf j.val)⟩⟩

theorem triple_labels {I : Instance} (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1)
    (j : ↥(tttRows f)) : Nonempty (TripleLabels I f j.val) := by
  classical
  let M := rowMedium I (optRow f j.val)
  have hcard : Fintype.card ↥M = 3 := by rw [Fintype.card_coe]; exact (ttt_row_card f j).2
  let R := sizeRank ↥M (fun i => I.size i.val)
  let e : Fin 3 ≃ ↥M := (finCongr hcard.symm).trans R.enumeration
  let l := (e 0).val
  let m := (e 1).val
  let h := (e 2).val
  have inj : Function.Injective (fun i : Fin 3 => (e i).val) := Subtype.val_injective.comp e.injective
  have hlm : l ≠ m := inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have hlh : l ≠ h := inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have hmh : m ≠ h := inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have hmono : Monotone (fun i : Fin 3 => I.size (e i).val) := by
    intro a b hab
    exact R.ordered (show finCongr hcard.symm a ≤ finCongr hcard.symm b from hab)
  obtain ⟨hlrow, hls⟩ := mem_rowMedium.mp (e 0).property
  obtain ⟨hmrow, hms⟩ := mem_rowMedium.mp (e 1).property
  obtain ⟨hhrow, hhs⟩ := mem_rowMedium.mp (e 2).property
  have hsub : ({l, m, h} : Finset (Label I)) ⊆ optRow f j.val := by
    simp [Finset.insert_subset_iff, l, m, h, hlrow, hmrow, hhrow]
  have hV := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub (fun i _ _ => (I.size_pos i).le)
  rw [Finset.sum_insert (by simp [hlm, hlh]), Finset.sum_insert (by simpa using hmh), Finset.sum_singleton] at hV
  have ht : I.size l + I.size m + I.size h ≤ 1 := by
    have hr : (∑ i ∈ optRow f j.val, I.size i) ≤ 1 := hf j.val
    linarith only [hV, hr]
  exact ⟨⟨l, m, h, mem_optRow.mp hlrow, mem_optRow.mp hmrow, mem_optRow.mp hhrow,
    hlm, hlh, hmh, hls, hms, hhs, hmono (by decide : (0 : Fin 3) ≤ 1), hmono (by decide : (1 : Fin 3) ≤ 2), ht⟩⟩

theorem pair_size_lt_three_quarters {I : Instance} {f : Assignment I} {j : Rows I} (a : PairLabels I f j) :
    I.size a.big < 3 / 4 := by linarith only [a.total_le, a.mate_size.1]

theorem triple_min_le_third {I : Instance} {f : Assignment I} {j : Rows I} (a : TripleLabels I f j) :
    I.size a.lo ≤ 1 / 3 := by linarith only [a.total_le, a.le_first, a.le_last]

theorem triple_mid_lt_three_eighths {I : Instance} {f : Assignment I} {j : Rows I} (a : TripleLabels I f j) :
    I.size a.mid < 3 / 8 := by linarith only [a.total_le, a.le_last, a.lo_size.1]

theorem triple_min_le_complement {I : Instance} {f : Assignment I} {j : Rows I} (a : TripleLabels I f j)
    {m : ℝ} (hm : m ≤ I.size a.mid) : I.size a.lo ≤ 1 - 2 * m := by
  linarith only [a.total_le, a.le_last, hm]

end

end BFAbsolute.Tail
