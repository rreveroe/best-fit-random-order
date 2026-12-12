import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3129 : block 3129 = true := by decide +kernel
private theorem block_3130 : block 3130 = true := by decide +kernel
private theorem block_3131 : block 3131 = true := by decide +kernel
private theorem block_3132 : block 3132 = true := by decide +kernel
private theorem block_3133 : block 3133 = true := by decide +kernel
private theorem block_3134 : block 3134 = true := by decide +kernel
private theorem block_3135 : block 3135 = true := by decide +kernel

theorem checked_S447 (b : ℕ) (hl : 3129 ≤ b) (hh : b < 3136) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3129 ∨ b = 3130 ∨ b = 3131 ∨ b = 3132 ∨ b = 3133 ∨ b = 3134 ∨ b = 3135 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3129
  · exact block_3130
  · exact block_3131
  · exact block_3132
  · exact block_3133
  · exact block_3134
  · exact block_3135

end BFAsymptotic.ExactNode.CachedNode15Sorted
