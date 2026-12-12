import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_3129 : block 3129 = true := by decide +kernel
private theorem block_3130 : block 3130 = true := by decide +kernel
private theorem block_3131 : block 3131 = true := by decide +kernel
private theorem block_3132 : block 3132 = true := by decide +kernel
private theorem block_3133 : block 3133 = true := by decide +kernel
private theorem block_3134 : block 3134 = true := by decide +kernel
private theorem block_3135 : block 3135 = true := by decide +kernel

theorem checked_S223 (b : ℕ) (hl : 3122 ≤ b) (hh : b < 3136) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3122 ∨ b = 3123 ∨ b = 3124 ∨ b = 3125 ∨ b = 3126 ∨ b = 3127 ∨ b = 3128 ∨ b = 3129 ∨ b = 3130 ∨ b = 3131 ∨ b = 3132 ∨ b = 3133 ∨ b = 3134 ∨ b = 3135 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3122
  · exact block_3123
  · exact block_3124
  · exact block_3125
  · exact block_3126
  · exact block_3127
  · exact block_3128
  · exact block_3129
  · exact block_3130
  · exact block_3131
  · exact block_3132
  · exact block_3133
  · exact block_3134
  · exact block_3135

end BFAsymptotic.ExactNode.CachedNode22
