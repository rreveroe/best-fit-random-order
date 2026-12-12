import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1554 : block 1554 = true := by decide +kernel
private theorem block_1555 : block 1555 = true := by decide +kernel
private theorem block_1556 : block 1556 = true := by decide +kernel
private theorem block_1557 : block 1557 = true := by decide +kernel
private theorem block_1558 : block 1558 = true := by decide +kernel
private theorem block_1559 : block 1559 = true := by decide +kernel
private theorem block_1560 : block 1560 = true := by decide +kernel

theorem checked_S222 (b : ℕ) (hl : 1554 ≤ b) (hh : b < 1561) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1554 ∨ b = 1555 ∨ b = 1556 ∨ b = 1557 ∨ b = 1558 ∨ b = 1559 ∨ b = 1560 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1554
  · exact block_1555
  · exact block_1556
  · exact block_1557
  · exact block_1558
  · exact block_1559
  · exact block_1560

end BFAsymptotic.ExactNode.CachedNode15Sorted
