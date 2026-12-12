import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1610 : block 1610 = true := by decide +kernel
private theorem block_1611 : block 1611 = true := by decide +kernel
private theorem block_1612 : block 1612 = true := by decide +kernel
private theorem block_1613 : block 1613 = true := by decide +kernel
private theorem block_1614 : block 1614 = true := by decide +kernel
private theorem block_1615 : block 1615 = true := by decide +kernel
private theorem block_1616 : block 1616 = true := by decide +kernel

theorem checked_S230 (b : ℕ) (hl : 1610 ≤ b) (hh : b < 1617) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1610 ∨ b = 1611 ∨ b = 1612 ∨ b = 1613 ∨ b = 1614 ∨ b = 1615 ∨ b = 1616 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1610
  · exact block_1611
  · exact block_1612
  · exact block_1613
  · exact block_1614
  · exact block_1615
  · exact block_1616

end BFAsymptotic.ExactNode.CachedNode15Sorted
