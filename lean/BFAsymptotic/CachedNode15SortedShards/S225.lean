import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1575 : block 1575 = true := by decide +kernel
private theorem block_1576 : block 1576 = true := by decide +kernel
private theorem block_1577 : block 1577 = true := by decide +kernel
private theorem block_1578 : block 1578 = true := by decide +kernel
private theorem block_1579 : block 1579 = true := by decide +kernel
private theorem block_1580 : block 1580 = true := by decide +kernel
private theorem block_1581 : block 1581 = true := by decide +kernel

theorem checked_S225 (b : ℕ) (hl : 1575 ≤ b) (hh : b < 1582) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1575 ∨ b = 1576 ∨ b = 1577 ∨ b = 1578 ∨ b = 1579 ∨ b = 1580 ∨ b = 1581 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1575
  · exact block_1576
  · exact block_1577
  · exact block_1578
  · exact block_1579
  · exact block_1580
  · exact block_1581

end BFAsymptotic.ExactNode.CachedNode15Sorted
