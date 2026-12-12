import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2121 : block 2121 = true := by decide +kernel
private theorem block_2122 : block 2122 = true := by decide +kernel
private theorem block_2123 : block 2123 = true := by decide +kernel
private theorem block_2124 : block 2124 = true := by decide +kernel
private theorem block_2125 : block 2125 = true := by decide +kernel
private theorem block_2126 : block 2126 = true := by decide +kernel
private theorem block_2127 : block 2127 = true := by decide +kernel

theorem checked_S303 (b : ℕ) (hl : 2121 ≤ b) (hh : b < 2128) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2121 ∨ b = 2122 ∨ b = 2123 ∨ b = 2124 ∨ b = 2125 ∨ b = 2126 ∨ b = 2127 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2121
  · exact block_2122
  · exact block_2123
  · exact block_2124
  · exact block_2125
  · exact block_2126
  · exact block_2127

end BFAsymptotic.ExactNode.CachedNode15Sorted
