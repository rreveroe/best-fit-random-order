import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1743 : block 1743 = true := by decide +kernel
private theorem block_1744 : block 1744 = true := by decide +kernel
private theorem block_1745 : block 1745 = true := by decide +kernel
private theorem block_1746 : block 1746 = true := by decide +kernel
private theorem block_1747 : block 1747 = true := by decide +kernel
private theorem block_1748 : block 1748 = true := by decide +kernel
private theorem block_1749 : block 1749 = true := by decide +kernel

theorem checked_S249 (b : ℕ) (hl : 1743 ≤ b) (hh : b < 1750) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1743 ∨ b = 1744 ∨ b = 1745 ∨ b = 1746 ∨ b = 1747 ∨ b = 1748 ∨ b = 1749 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1743
  · exact block_1744
  · exact block_1745
  · exact block_1746
  · exact block_1747
  · exact block_1748
  · exact block_1749

end BFAsymptotic.ExactNode.CachedNode15Sorted
