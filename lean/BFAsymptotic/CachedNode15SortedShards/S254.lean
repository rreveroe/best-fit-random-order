import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1778 : block 1778 = true := by decide +kernel
private theorem block_1779 : block 1779 = true := by decide +kernel
private theorem block_1780 : block 1780 = true := by decide +kernel
private theorem block_1781 : block 1781 = true := by decide +kernel
private theorem block_1782 : block 1782 = true := by decide +kernel
private theorem block_1783 : block 1783 = true := by decide +kernel
private theorem block_1784 : block 1784 = true := by decide +kernel

theorem checked_S254 (b : ℕ) (hl : 1778 ≤ b) (hh : b < 1785) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1778 ∨ b = 1779 ∨ b = 1780 ∨ b = 1781 ∨ b = 1782 ∨ b = 1783 ∨ b = 1784 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1778
  · exact block_1779
  · exact block_1780
  · exact block_1781
  · exact block_1782
  · exact block_1783
  · exact block_1784

end BFAsymptotic.ExactNode.CachedNode15Sorted
