import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1736 : block 1736 = true := by decide +kernel
private theorem block_1737 : block 1737 = true := by decide +kernel
private theorem block_1738 : block 1738 = true := by decide +kernel
private theorem block_1739 : block 1739 = true := by decide +kernel
private theorem block_1740 : block 1740 = true := by decide +kernel
private theorem block_1741 : block 1741 = true := by decide +kernel
private theorem block_1742 : block 1742 = true := by decide +kernel

theorem checked_S248 (b : ℕ) (hl : 1736 ≤ b) (hh : b < 1743) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1736 ∨ b = 1737 ∨ b = 1738 ∨ b = 1739 ∨ b = 1740 ∨ b = 1741 ∨ b = 1742 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1736
  · exact block_1737
  · exact block_1738
  · exact block_1739
  · exact block_1740
  · exact block_1741
  · exact block_1742

end BFAsymptotic.ExactNode.CachedNode15Sorted
