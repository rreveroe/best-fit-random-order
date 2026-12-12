import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1673 : block 1673 = true := by decide +kernel
private theorem block_1674 : block 1674 = true := by decide +kernel
private theorem block_1675 : block 1675 = true := by decide +kernel
private theorem block_1676 : block 1676 = true := by decide +kernel
private theorem block_1677 : block 1677 = true := by decide +kernel
private theorem block_1678 : block 1678 = true := by decide +kernel
private theorem block_1679 : block 1679 = true := by decide +kernel

theorem checked_S239 (b : ℕ) (hl : 1673 ≤ b) (hh : b < 1680) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1673 ∨ b = 1674 ∨ b = 1675 ∨ b = 1676 ∨ b = 1677 ∨ b = 1678 ∨ b = 1679 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1673
  · exact block_1674
  · exact block_1675
  · exact block_1676
  · exact block_1677
  · exact block_1678
  · exact block_1679

end BFAsymptotic.ExactNode.CachedNode15Sorted
