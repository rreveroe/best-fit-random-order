import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1750 : block 1750 = true := by decide +kernel
private theorem block_1751 : block 1751 = true := by decide +kernel
private theorem block_1752 : block 1752 = true := by decide +kernel
private theorem block_1753 : block 1753 = true := by decide +kernel
private theorem block_1754 : block 1754 = true := by decide +kernel
private theorem block_1755 : block 1755 = true := by decide +kernel
private theorem block_1756 : block 1756 = true := by decide +kernel

theorem checked_S250 (b : ℕ) (hl : 1750 ≤ b) (hh : b < 1757) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1750 ∨ b = 1751 ∨ b = 1752 ∨ b = 1753 ∨ b = 1754 ∨ b = 1755 ∨ b = 1756 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1750
  · exact block_1751
  · exact block_1752
  · exact block_1753
  · exact block_1754
  · exact block_1755
  · exact block_1756

end BFAsymptotic.ExactNode.CachedNode15Sorted
