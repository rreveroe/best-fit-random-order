import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1848 : block 1848 = true := by decide +kernel
private theorem block_1849 : block 1849 = true := by decide +kernel
private theorem block_1850 : block 1850 = true := by decide +kernel
private theorem block_1851 : block 1851 = true := by decide +kernel
private theorem block_1852 : block 1852 = true := by decide +kernel
private theorem block_1853 : block 1853 = true := by decide +kernel
private theorem block_1854 : block 1854 = true := by decide +kernel

theorem checked_S264 (b : ℕ) (hl : 1848 ≤ b) (hh : b < 1855) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1848 ∨ b = 1849 ∨ b = 1850 ∨ b = 1851 ∨ b = 1852 ∨ b = 1853 ∨ b = 1854 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1848
  · exact block_1849
  · exact block_1850
  · exact block_1851
  · exact block_1852
  · exact block_1853
  · exact block_1854

end BFAsymptotic.ExactNode.CachedNode15Sorted
