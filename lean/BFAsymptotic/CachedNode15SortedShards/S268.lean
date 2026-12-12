import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1876 : block 1876 = true := by decide +kernel
private theorem block_1877 : block 1877 = true := by decide +kernel
private theorem block_1878 : block 1878 = true := by decide +kernel
private theorem block_1879 : block 1879 = true := by decide +kernel
private theorem block_1880 : block 1880 = true := by decide +kernel
private theorem block_1881 : block 1881 = true := by decide +kernel
private theorem block_1882 : block 1882 = true := by decide +kernel

theorem checked_S268 (b : ℕ) (hl : 1876 ≤ b) (hh : b < 1883) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1876 ∨ b = 1877 ∨ b = 1878 ∨ b = 1879 ∨ b = 1880 ∨ b = 1881 ∨ b = 1882 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1876
  · exact block_1877
  · exact block_1878
  · exact block_1879
  · exact block_1880
  · exact block_1881
  · exact block_1882

end BFAsymptotic.ExactNode.CachedNode15Sorted
