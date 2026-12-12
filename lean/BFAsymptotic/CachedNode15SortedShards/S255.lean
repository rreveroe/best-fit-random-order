import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1785 : block 1785 = true := by decide +kernel
private theorem block_1786 : block 1786 = true := by decide +kernel
private theorem block_1787 : block 1787 = true := by decide +kernel
private theorem block_1788 : block 1788 = true := by decide +kernel
private theorem block_1789 : block 1789 = true := by decide +kernel
private theorem block_1790 : block 1790 = true := by decide +kernel
private theorem block_1791 : block 1791 = true := by decide +kernel

theorem checked_S255 (b : ℕ) (hl : 1785 ≤ b) (hh : b < 1792) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1785 ∨ b = 1786 ∨ b = 1787 ∨ b = 1788 ∨ b = 1789 ∨ b = 1790 ∨ b = 1791 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1785
  · exact block_1786
  · exact block_1787
  · exact block_1788
  · exact block_1789
  · exact block_1790
  · exact block_1791

end BFAsymptotic.ExactNode.CachedNode15Sorted
