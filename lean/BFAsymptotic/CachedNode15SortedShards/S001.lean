import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7 : block 7 = true := by decide +kernel
private theorem block_8 : block 8 = true := by decide +kernel
private theorem block_9 : block 9 = true := by decide +kernel
private theorem block_10 : block 10 = true := by decide +kernel
private theorem block_11 : block 11 = true := by decide +kernel
private theorem block_12 : block 12 = true := by decide +kernel
private theorem block_13 : block 13 = true := by decide +kernel

theorem checked_S001 (b : ℕ) (hl : 7 ≤ b) (hh : b < 14) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13

end BFAsymptotic.ExactNode.CachedNode15Sorted
