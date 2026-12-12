import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2107 : block 2107 = true := by decide +kernel
private theorem block_2108 : block 2108 = true := by decide +kernel
private theorem block_2109 : block 2109 = true := by decide +kernel
private theorem block_2110 : block 2110 = true := by decide +kernel
private theorem block_2111 : block 2111 = true := by decide +kernel
private theorem block_2112 : block 2112 = true := by decide +kernel
private theorem block_2113 : block 2113 = true := by decide +kernel

theorem checked_S301 (b : ℕ) (hl : 2107 ≤ b) (hh : b < 2114) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2107 ∨ b = 2108 ∨ b = 2109 ∨ b = 2110 ∨ b = 2111 ∨ b = 2112 ∨ b = 2113 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2107
  · exact block_2108
  · exact block_2109
  · exact block_2110
  · exact block_2111
  · exact block_2112
  · exact block_2113

end BFAsymptotic.ExactNode.CachedNode15Sorted
