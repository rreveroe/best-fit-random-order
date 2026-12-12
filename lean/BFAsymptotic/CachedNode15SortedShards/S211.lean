import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1477 : block 1477 = true := by decide +kernel
private theorem block_1478 : block 1478 = true := by decide +kernel
private theorem block_1479 : block 1479 = true := by decide +kernel
private theorem block_1480 : block 1480 = true := by decide +kernel
private theorem block_1481 : block 1481 = true := by decide +kernel
private theorem block_1482 : block 1482 = true := by decide +kernel
private theorem block_1483 : block 1483 = true := by decide +kernel

theorem checked_S211 (b : ℕ) (hl : 1477 ≤ b) (hh : b < 1484) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1477 ∨ b = 1478 ∨ b = 1479 ∨ b = 1480 ∨ b = 1481 ∨ b = 1482 ∨ b = 1483 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1477
  · exact block_1478
  · exact block_1479
  · exact block_1480
  · exact block_1481
  · exact block_1482
  · exact block_1483

end BFAsymptotic.ExactNode.CachedNode15Sorted
