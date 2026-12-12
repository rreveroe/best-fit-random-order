import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3132 : block 3132 = true := by decide +kernel
private theorem block_3133 : block 3133 = true := by decide +kernel
private theorem block_3134 : block 3134 = true := by decide +kernel
private theorem block_3135 : block 3135 = true := by decide +kernel
private theorem block_3136 : block 3136 = true := by decide +kernel
private theorem block_3137 : block 3137 = true := by decide +kernel
private theorem block_3138 : block 3138 = true := by decide +kernel
private theorem block_3139 : block 3139 = true := by decide +kernel
private theorem block_3140 : block 3140 = true := by decide +kernel

theorem checked_S348 (b : ℕ) (hl : 3132 ≤ b) (hh : b < 3141) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3132 ∨ b = 3133 ∨ b = 3134 ∨ b = 3135 ∨ b = 3136 ∨ b = 3137 ∨ b = 3138 ∨ b = 3139 ∨ b = 3140 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3132
  · exact block_3133
  · exact block_3134
  · exact block_3135
  · exact block_3136
  · exact block_3137
  · exact block_3138
  · exact block_3139
  · exact block_3140

end BFAsymptotic.ExactNode.CachedNode16
