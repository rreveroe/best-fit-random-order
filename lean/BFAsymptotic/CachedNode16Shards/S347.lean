import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3123 : block 3123 = true := by decide +kernel
private theorem block_3124 : block 3124 = true := by decide +kernel
private theorem block_3125 : block 3125 = true := by decide +kernel
private theorem block_3126 : block 3126 = true := by decide +kernel
private theorem block_3127 : block 3127 = true := by decide +kernel
private theorem block_3128 : block 3128 = true := by decide +kernel
private theorem block_3129 : block 3129 = true := by decide +kernel
private theorem block_3130 : block 3130 = true := by decide +kernel
private theorem block_3131 : block 3131 = true := by decide +kernel

theorem checked_S347 (b : ℕ) (hl : 3123 ≤ b) (hh : b < 3132) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3123 ∨ b = 3124 ∨ b = 3125 ∨ b = 3126 ∨ b = 3127 ∨ b = 3128 ∨ b = 3129 ∨ b = 3130 ∨ b = 3131 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3123
  · exact block_3124
  · exact block_3125
  · exact block_3126
  · exact block_3127
  · exact block_3128
  · exact block_3129
  · exact block_3130
  · exact block_3131

end BFAsymptotic.ExactNode.CachedNode16
