import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1491 : block 1491 = true := by decide +kernel
private theorem block_1492 : block 1492 = true := by decide +kernel
private theorem block_1493 : block 1493 = true := by decide +kernel
private theorem block_1494 : block 1494 = true := by decide +kernel
private theorem block_1495 : block 1495 = true := by decide +kernel
private theorem block_1496 : block 1496 = true := by decide +kernel
private theorem block_1497 : block 1497 = true := by decide +kernel

theorem checked_S213 (b : ℕ) (hl : 1491 ≤ b) (hh : b < 1498) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1491 ∨ b = 1492 ∨ b = 1493 ∨ b = 1494 ∨ b = 1495 ∨ b = 1496 ∨ b = 1497 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1491
  · exact block_1492
  · exact block_1493
  · exact block_1494
  · exact block_1495
  · exact block_1496
  · exact block_1497

end BFAsymptotic.ExactNode.CachedNode15Sorted
