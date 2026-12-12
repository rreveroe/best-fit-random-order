import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1526 : block 1526 = true := by decide +kernel
private theorem block_1527 : block 1527 = true := by decide +kernel
private theorem block_1528 : block 1528 = true := by decide +kernel
private theorem block_1529 : block 1529 = true := by decide +kernel
private theorem block_1530 : block 1530 = true := by decide +kernel
private theorem block_1531 : block 1531 = true := by decide +kernel
private theorem block_1532 : block 1532 = true := by decide +kernel

theorem checked_S218 (b : ℕ) (hl : 1526 ≤ b) (hh : b < 1533) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1526 ∨ b = 1527 ∨ b = 1528 ∨ b = 1529 ∨ b = 1530 ∨ b = 1531 ∨ b = 1532 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1526
  · exact block_1527
  · exact block_1528
  · exact block_1529
  · exact block_1530
  · exact block_1531
  · exact block_1532

end BFAsymptotic.ExactNode.CachedNode15Sorted
