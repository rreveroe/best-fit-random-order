import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_119 : block 119 = true := by decide +kernel
private theorem block_120 : block 120 = true := by decide +kernel
private theorem block_121 : block 121 = true := by decide +kernel
private theorem block_122 : block 122 = true := by decide +kernel
private theorem block_123 : block 123 = true := by decide +kernel
private theorem block_124 : block 124 = true := by decide +kernel
private theorem block_125 : block 125 = true := by decide +kernel

theorem checked_S017 (b : ℕ) (hl : 119 ≤ b) (hh : b < 126) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 119 ∨ b = 120 ∨ b = 121 ∨ b = 122 ∨ b = 123 ∨ b = 124 ∨ b = 125 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_119
  · exact block_120
  · exact block_121
  · exact block_122
  · exact block_123
  · exact block_124
  · exact block_125

end BFAsymptotic.ExactNode.CachedNode15Sorted
