import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1547 : block 1547 = true := by decide +kernel
private theorem block_1548 : block 1548 = true := by decide +kernel
private theorem block_1549 : block 1549 = true := by decide +kernel
private theorem block_1550 : block 1550 = true := by decide +kernel
private theorem block_1551 : block 1551 = true := by decide +kernel
private theorem block_1552 : block 1552 = true := by decide +kernel
private theorem block_1553 : block 1553 = true := by decide +kernel

theorem checked_S221 (b : ℕ) (hl : 1547 ≤ b) (hh : b < 1554) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1547 ∨ b = 1548 ∨ b = 1549 ∨ b = 1550 ∨ b = 1551 ∨ b = 1552 ∨ b = 1553 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1547
  · exact block_1548
  · exact block_1549
  · exact block_1550
  · exact block_1551
  · exact block_1552
  · exact block_1553

end BFAsymptotic.ExactNode.CachedNode15Sorted
