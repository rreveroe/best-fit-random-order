import BFAsymptotic.NodeLowArchive
import BFAsymptotic.BellmanArchive

namespace BFAsymptotic.Bellman.Archive

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

private def rowLow (i : ℕ) : Bool := decide (lowLookup (fingerprint (data.row i).stock) ≤ (data.row i).lower)
private def blockLow (j : ℕ) : Bool := (List.range' (14*j) 14).all rowLow

private theorem block_0 : blockLow 0 = true := by decide +kernel
private theorem block_1 : blockLow 1 = true := by decide +kernel
private theorem block_2 : blockLow 2 = true := by decide +kernel
private theorem block_3 : blockLow 3 = true := by decide +kernel
private theorem block_4 : blockLow 4 = true := by decide +kernel
private theorem block_5 : blockLow 5 = true := by decide +kernel
private theorem block_6 : blockLow 6 = true := by decide +kernel
private theorem block_7 : blockLow 7 = true := by decide +kernel
private theorem block_8 : blockLow 8 = true := by decide +kernel
private theorem block_9 : blockLow 9 = true := by decide +kernel
private theorem block_10 : blockLow 10 = true := by decide +kernel
private theorem block_11 : blockLow 11 = true := by decide +kernel
private theorem block_12 : blockLow 12 = true := by decide +kernel
private theorem block_13 : blockLow 13 = true := by decide +kernel
private theorem block_14 : blockLow 14 = true := by decide +kernel
private theorem block_15 : blockLow 15 = true := by decide +kernel
private theorem block_16 : blockLow 16 = true := by decide +kernel
private theorem block_17 : blockLow 17 = true := by decide +kernel
private theorem block_18 : blockLow 18 = true := by decide +kernel
private theorem block_19 : blockLow 19 = true := by decide +kernel
private theorem block_20 : blockLow 20 = true := by decide +kernel
private theorem block_21 : blockLow 21 = true := by decide +kernel
private theorem block_22 : blockLow 22 = true := by decide +kernel
private theorem block_23 : blockLow 23 = true := by decide +kernel
private theorem block_24 : blockLow 24 = true := by decide +kernel
private theorem block_25 : blockLow 25 = true := by decide +kernel
private theorem block_26 : blockLow 26 = true := by decide +kernel
private theorem block_27 : blockLow 27 = true := by decide +kernel
private theorem block_28 : blockLow 28 = true := by decide +kernel
private theorem block_29 : blockLow 29 = true := by decide +kernel
private theorem block_30 : blockLow 30 = true := by decide +kernel
private theorem block_31 : blockLow 31 = true := by decide +kernel
private theorem block_32 : blockLow 32 = true := by decide +kernel
private theorem block_33 : blockLow 33 = true := by decide +kernel
private theorem block_34 : blockLow 34 = true := by decide +kernel
private theorem block_35 : blockLow 35 = true := by decide +kernel
private theorem block_36 : blockLow 36 = true := by decide +kernel
private theorem block_37 : blockLow 37 = true := by decide +kernel
private theorem block_38 : blockLow 38 = true := by decide +kernel

/-- The proposed lookup is below every corresponding archived row, so
using it at a cutoff is directionally valid in the full Bellman proof. -/
theorem low_dictionary_valid (i : ℕ) (hi : i < data.length) :
    lowLookup (fingerprint (data.row i).stock) ≤ (data.row i).lower := by
  have hk : i/14 < 39 := by change i < 546 at hi; omega
  have h : blockLow (i/14) = true := by
    generalize he : i/14 = k at *
    have hs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
    · exact block_15
    · exact block_16
    · exact block_17
    · exact block_18
    · exact block_19
    · exact block_20
    · exact block_21
    · exact block_22
    · exact block_23
    · exact block_24
    · exact block_25
    · exact block_26
    · exact block_27
    · exact block_28
    · exact block_29
    · exact block_30
    · exact block_31
    · exact block_32
    · exact block_33
    · exact block_34
    · exact block_35
    · exact block_36
    · exact block_37
    · exact block_38
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr (by omega)))

end BFAsymptotic.Bellman.Archive
