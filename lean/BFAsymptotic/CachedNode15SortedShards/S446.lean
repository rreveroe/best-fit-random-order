import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3122 : block 3122 = true := by decide +kernel
private theorem block_3123 : block 3123 = true := by decide +kernel
private theorem block_3124 : block 3124 = true := by decide +kernel
private theorem block_3125 : block 3125 = true := by decide +kernel
private theorem block_3126 : block 3126 = true := by decide +kernel
private theorem block_3127 : block 3127 = true := by decide +kernel
private theorem block_3128 : block 3128 = true := by decide +kernel

theorem checked_S446 (b : ℕ) (hl : 3122 ≤ b) (hh : b < 3129) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3122 ∨ b = 3123 ∨ b = 3124 ∨ b = 3125 ∨ b = 3126 ∨ b = 3127 ∨ b = 3128 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3122
  · exact block_3123
  · exact block_3124
  · exact block_3125
  · exact block_3126
  · exact block_3127
  · exact block_3128

end BFAsymptotic.ExactNode.CachedNode15Sorted
