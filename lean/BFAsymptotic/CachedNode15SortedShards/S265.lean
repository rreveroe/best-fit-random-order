import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1855 : block 1855 = true := by decide +kernel
private theorem block_1856 : block 1856 = true := by decide +kernel
private theorem block_1857 : block 1857 = true := by decide +kernel
private theorem block_1858 : block 1858 = true := by decide +kernel
private theorem block_1859 : block 1859 = true := by decide +kernel
private theorem block_1860 : block 1860 = true := by decide +kernel
private theorem block_1861 : block 1861 = true := by decide +kernel

theorem checked_S265 (b : ℕ) (hl : 1855 ≤ b) (hh : b < 1862) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1855 ∨ b = 1856 ∨ b = 1857 ∨ b = 1858 ∨ b = 1859 ∨ b = 1860 ∨ b = 1861 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1855
  · exact block_1856
  · exact block_1857
  · exact block_1858
  · exact block_1859
  · exact block_1860
  · exact block_1861

end BFAsymptotic.ExactNode.CachedNode15Sorted
