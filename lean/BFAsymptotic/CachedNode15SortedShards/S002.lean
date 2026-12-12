import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_14 : block 14 = true := by decide +kernel
private theorem block_15 : block 15 = true := by decide +kernel
private theorem block_16 : block 16 = true := by decide +kernel
private theorem block_17 : block 17 = true := by decide +kernel
private theorem block_18 : block 18 = true := by decide +kernel
private theorem block_19 : block 19 = true := by decide +kernel
private theorem block_20 : block 20 = true := by decide +kernel

theorem checked_S002 (b : ℕ) (hl : 14 ≤ b) (hh : b < 21) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20

end BFAsymptotic.ExactNode.CachedNode15Sorted
