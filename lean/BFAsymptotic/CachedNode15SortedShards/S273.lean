import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1911 : block 1911 = true := by decide +kernel
private theorem block_1912 : block 1912 = true := by decide +kernel
private theorem block_1913 : block 1913 = true := by decide +kernel
private theorem block_1914 : block 1914 = true := by decide +kernel
private theorem block_1915 : block 1915 = true := by decide +kernel
private theorem block_1916 : block 1916 = true := by decide +kernel
private theorem block_1917 : block 1917 = true := by decide +kernel

theorem checked_S273 (b : ℕ) (hl : 1911 ≤ b) (hh : b < 1918) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1911 ∨ b = 1912 ∨ b = 1913 ∨ b = 1914 ∨ b = 1915 ∨ b = 1916 ∨ b = 1917 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1911
  · exact block_1912
  · exact block_1913
  · exact block_1914
  · exact block_1915
  · exact block_1916
  · exact block_1917

end BFAsymptotic.ExactNode.CachedNode15Sorted
