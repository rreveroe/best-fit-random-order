import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1764 : block 1764 = true := by decide +kernel
private theorem block_1765 : block 1765 = true := by decide +kernel
private theorem block_1766 : block 1766 = true := by decide +kernel
private theorem block_1767 : block 1767 = true := by decide +kernel
private theorem block_1768 : block 1768 = true := by decide +kernel
private theorem block_1769 : block 1769 = true := by decide +kernel
private theorem block_1770 : block 1770 = true := by decide +kernel

theorem checked_S252 (b : ℕ) (hl : 1764 ≤ b) (hh : b < 1771) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1764 ∨ b = 1765 ∨ b = 1766 ∨ b = 1767 ∨ b = 1768 ∨ b = 1769 ∨ b = 1770 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1764
  · exact block_1765
  · exact block_1766
  · exact block_1767
  · exact block_1768
  · exact block_1769
  · exact block_1770

end BFAsymptotic.ExactNode.CachedNode15Sorted
