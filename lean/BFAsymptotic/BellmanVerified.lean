import BFAsymptotic.BellmanArchive

namespace BFAsymptotic.Bellman.Archive

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def blockOK (k : ℕ) : Bool := (List.range' (14*k) 14).all (rowOK data)

private theorem block_0 : blockOK 0 = true := by decide +kernel
private theorem block_1 : blockOK 1 = true := by decide +kernel
private theorem block_2 : blockOK 2 = true := by decide +kernel
private theorem block_3 : blockOK 3 = true := by decide +kernel
private theorem block_4 : blockOK 4 = true := by decide +kernel
private theorem block_5 : blockOK 5 = true := by decide +kernel
private theorem block_6 : blockOK 6 = true := by decide +kernel
private theorem block_7 : blockOK 7 = true := by decide +kernel
private theorem block_8 : blockOK 8 = true := by decide +kernel
private theorem block_9 : blockOK 9 = true := by decide +kernel
private theorem block_10 : blockOK 10 = true := by decide +kernel
private theorem block_11 : blockOK 11 = true := by decide +kernel
private theorem block_12 : blockOK 12 = true := by decide +kernel
private theorem block_13 : blockOK 13 = true := by decide +kernel
private theorem block_14 : blockOK 14 = true := by decide +kernel
private theorem block_15 : blockOK 15 = true := by decide +kernel
private theorem block_16 : blockOK 16 = true := by decide +kernel
private theorem block_17 : blockOK 17 = true := by decide +kernel
private theorem block_18 : blockOK 18 = true := by decide +kernel
private theorem block_19 : blockOK 19 = true := by decide +kernel
private theorem block_20 : blockOK 20 = true := by decide +kernel
private theorem block_21 : blockOK 21 = true := by decide +kernel
private theorem block_22 : blockOK 22 = true := by decide +kernel
private theorem block_23 : blockOK 23 = true := by decide +kernel
private theorem block_24 : blockOK 24 = true := by decide +kernel
private theorem block_25 : blockOK 25 = true := by decide +kernel
private theorem block_26 : blockOK 26 = true := by decide +kernel
private theorem block_27 : blockOK 27 = true := by decide +kernel
private theorem block_28 : blockOK 28 = true := by decide +kernel
private theorem block_29 : blockOK 29 = true := by decide +kernel
private theorem block_30 : blockOK 30 = true := by decide +kernel
private theorem block_31 : blockOK 31 = true := by decide +kernel
private theorem block_32 : blockOK 32 = true := by decide +kernel
private theorem block_33 : blockOK 33 = true := by decide +kernel
private theorem block_34 : blockOK 34 = true := by decide +kernel
private theorem block_35 : blockOK 35 = true := by decide +kernel
private theorem block_36 : blockOK 36 = true := by decide +kernel
private theorem block_37 : blockOK 37 = true := by decide +kernel
private theorem block_38 : blockOK 38 = true := by decide +kernel

theorem validated : Valid data := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hk : i / 14 < 39 := by change i < 546 at hi; omega
  have hblock : blockOK (i/14) = true := by
    generalize h : i/14 = k at *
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
  exact List.all_eq_true.mp hblock i (List.mem_range'_1.mpr (by omega))

end BFAsymptotic.Bellman.Archive
