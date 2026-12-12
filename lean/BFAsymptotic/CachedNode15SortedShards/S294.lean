import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2058 : block 2058 = true := by decide +kernel
private theorem block_2059 : block 2059 = true := by decide +kernel
private theorem block_2060 : block 2060 = true := by decide +kernel
private theorem block_2061 : block 2061 = true := by decide +kernel
private theorem block_2062 : block 2062 = true := by decide +kernel
private theorem block_2063 : block 2063 = true := by decide +kernel
private theorem block_2064 : block 2064 = true := by decide +kernel

theorem checked_S294 (b : ℕ) (hl : 2058 ≤ b) (hh : b < 2065) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2058 ∨ b = 2059 ∨ b = 2060 ∨ b = 2061 ∨ b = 2062 ∨ b = 2063 ∨ b = 2064 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2058
  · exact block_2059
  · exact block_2060
  · exact block_2061
  · exact block_2062
  · exact block_2063
  · exact block_2064

end BFAsymptotic.ExactNode.CachedNode15Sorted
