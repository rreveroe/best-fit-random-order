import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1827 : block 1827 = true := by decide +kernel
private theorem block_1828 : block 1828 = true := by decide +kernel
private theorem block_1829 : block 1829 = true := by decide +kernel
private theorem block_1830 : block 1830 = true := by decide +kernel
private theorem block_1831 : block 1831 = true := by decide +kernel
private theorem block_1832 : block 1832 = true := by decide +kernel
private theorem block_1833 : block 1833 = true := by decide +kernel

theorem checked_S261 (b : ℕ) (hl : 1827 ≤ b) (hh : b < 1834) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1827 ∨ b = 1828 ∨ b = 1829 ∨ b = 1830 ∨ b = 1831 ∨ b = 1832 ∨ b = 1833 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1827
  · exact block_1828
  · exact block_1829
  · exact block_1830
  · exact block_1831
  · exact block_1832
  · exact block_1833

end BFAsymptotic.ExactNode.CachedNode15Sorted
