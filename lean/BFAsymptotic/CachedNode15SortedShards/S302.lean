import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2114 : block 2114 = true := by decide +kernel
private theorem block_2115 : block 2115 = true := by decide +kernel
private theorem block_2116 : block 2116 = true := by decide +kernel
private theorem block_2117 : block 2117 = true := by decide +kernel
private theorem block_2118 : block 2118 = true := by decide +kernel
private theorem block_2119 : block 2119 = true := by decide +kernel
private theorem block_2120 : block 2120 = true := by decide +kernel

theorem checked_S302 (b : ℕ) (hl : 2114 ≤ b) (hh : b < 2121) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2114 ∨ b = 2115 ∨ b = 2116 ∨ b = 2117 ∨ b = 2118 ∨ b = 2119 ∨ b = 2120 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2114
  · exact block_2115
  · exact block_2116
  · exact block_2117
  · exact block_2118
  · exact block_2119
  · exact block_2120

end BFAsymptotic.ExactNode.CachedNode15Sorted
