import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1869 : block 1869 = true := by decide +kernel
private theorem block_1870 : block 1870 = true := by decide +kernel
private theorem block_1871 : block 1871 = true := by decide +kernel
private theorem block_1872 : block 1872 = true := by decide +kernel
private theorem block_1873 : block 1873 = true := by decide +kernel
private theorem block_1874 : block 1874 = true := by decide +kernel
private theorem block_1875 : block 1875 = true := by decide +kernel

theorem checked_S267 (b : ℕ) (hl : 1869 ≤ b) (hh : b < 1876) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1869 ∨ b = 1870 ∨ b = 1871 ∨ b = 1872 ∨ b = 1873 ∨ b = 1874 ∨ b = 1875 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1869
  · exact block_1870
  · exact block_1871
  · exact block_1872
  · exact block_1873
  · exact block_1874
  · exact block_1875

end BFAsymptotic.ExactNode.CachedNode15Sorted
