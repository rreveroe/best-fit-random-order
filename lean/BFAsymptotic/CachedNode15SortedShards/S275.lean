import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1925 : block 1925 = true := by decide +kernel
private theorem block_1926 : block 1926 = true := by decide +kernel
private theorem block_1927 : block 1927 = true := by decide +kernel
private theorem block_1928 : block 1928 = true := by decide +kernel
private theorem block_1929 : block 1929 = true := by decide +kernel
private theorem block_1930 : block 1930 = true := by decide +kernel
private theorem block_1931 : block 1931 = true := by decide +kernel

theorem checked_S275 (b : ℕ) (hl : 1925 ≤ b) (hh : b < 1932) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1925 ∨ b = 1926 ∨ b = 1927 ∨ b = 1928 ∨ b = 1929 ∨ b = 1930 ∨ b = 1931 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1925
  · exact block_1926
  · exact block_1927
  · exact block_1928
  · exact block_1929
  · exact block_1930
  · exact block_1931

end BFAsymptotic.ExactNode.CachedNode15Sorted
