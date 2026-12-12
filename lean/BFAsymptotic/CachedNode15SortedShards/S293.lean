import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2051 : block 2051 = true := by decide +kernel
private theorem block_2052 : block 2052 = true := by decide +kernel
private theorem block_2053 : block 2053 = true := by decide +kernel
private theorem block_2054 : block 2054 = true := by decide +kernel
private theorem block_2055 : block 2055 = true := by decide +kernel
private theorem block_2056 : block 2056 = true := by decide +kernel
private theorem block_2057 : block 2057 = true := by decide +kernel

theorem checked_S293 (b : ℕ) (hl : 2051 ≤ b) (hh : b < 2058) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2051 ∨ b = 2052 ∨ b = 2053 ∨ b = 2054 ∨ b = 2055 ∨ b = 2056 ∨ b = 2057 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2051
  · exact block_2052
  · exact block_2053
  · exact block_2054
  · exact block_2055
  · exact block_2056
  · exact block_2057

end BFAsymptotic.ExactNode.CachedNode15Sorted
