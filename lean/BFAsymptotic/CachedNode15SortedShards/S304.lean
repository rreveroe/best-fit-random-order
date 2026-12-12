import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2128 : block 2128 = true := by decide +kernel
private theorem block_2129 : block 2129 = true := by decide +kernel
private theorem block_2130 : block 2130 = true := by decide +kernel
private theorem block_2131 : block 2131 = true := by decide +kernel
private theorem block_2132 : block 2132 = true := by decide +kernel
private theorem block_2133 : block 2133 = true := by decide +kernel
private theorem block_2134 : block 2134 = true := by decide +kernel

theorem checked_S304 (b : ℕ) (hl : 2128 ≤ b) (hh : b < 2135) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2128 ∨ b = 2129 ∨ b = 2130 ∨ b = 2131 ∨ b = 2132 ∨ b = 2133 ∨ b = 2134 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2128
  · exact block_2129
  · exact block_2130
  · exact block_2131
  · exact block_2132
  · exact block_2133
  · exact block_2134

end BFAsymptotic.ExactNode.CachedNode15Sorted
