import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1897 : block 1897 = true := by decide +kernel
private theorem block_1898 : block 1898 = true := by decide +kernel
private theorem block_1899 : block 1899 = true := by decide +kernel
private theorem block_1900 : block 1900 = true := by decide +kernel
private theorem block_1901 : block 1901 = true := by decide +kernel
private theorem block_1902 : block 1902 = true := by decide +kernel
private theorem block_1903 : block 1903 = true := by decide +kernel

theorem checked_S271 (b : ℕ) (hl : 1897 ≤ b) (hh : b < 1904) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1897 ∨ b = 1898 ∨ b = 1899 ∨ b = 1900 ∨ b = 1901 ∨ b = 1902 ∨ b = 1903 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1897
  · exact block_1898
  · exact block_1899
  · exact block_1900
  · exact block_1901
  · exact block_1902
  · exact block_1903

end BFAsymptotic.ExactNode.CachedNode15Sorted
