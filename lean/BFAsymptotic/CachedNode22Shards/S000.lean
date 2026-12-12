import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_0 : block 0 = true := by decide +kernel
private theorem block_1 : block 1 = true := by decide +kernel
private theorem block_2 : block 2 = true := by decide +kernel
private theorem block_3 : block 3 = true := by decide +kernel
private theorem block_4 : block 4 = true := by decide +kernel
private theorem block_5 : block 5 = true := by decide +kernel
private theorem block_6 : block 6 = true := by decide +kernel
private theorem block_7 : block 7 = true := by decide +kernel
private theorem block_8 : block 8 = true := by decide +kernel
private theorem block_9 : block 9 = true := by decide +kernel
private theorem block_10 : block 10 = true := by decide +kernel
private theorem block_11 : block 11 = true := by decide +kernel
private theorem block_12 : block 12 = true := by decide +kernel
private theorem block_13 : block 13 = true := by decide +kernel

theorem checked_S000 (b : ℕ) (hl : 0 ≤ b) (hh : b < 14) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end BFAsymptotic.ExactNode.CachedNode22
