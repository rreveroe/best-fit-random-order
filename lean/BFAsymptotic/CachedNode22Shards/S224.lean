import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3136 : block 3136 = true := by decide +kernel
private theorem block_3137 : block 3137 = true := by decide +kernel
private theorem block_3138 : block 3138 = true := by decide +kernel
private theorem block_3139 : block 3139 = true := by decide +kernel
private theorem block_3140 : block 3140 = true := by decide +kernel
private theorem block_3141 : block 3141 = true := by decide +kernel
private theorem block_3142 : block 3142 = true := by decide +kernel
private theorem block_3143 : block 3143 = true := by decide +kernel
private theorem block_3144 : block 3144 = true := by decide +kernel
private theorem block_3145 : block 3145 = true := by decide +kernel
private theorem block_3146 : block 3146 = true := by decide +kernel
private theorem block_3147 : block 3147 = true := by decide +kernel
private theorem block_3148 : block 3148 = true := by decide +kernel
private theorem block_3149 : block 3149 = true := by decide +kernel

theorem checked_S224 (b : ℕ) (hl : 3136 ≤ b) (hh : b < 3150) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3136 ∨ b = 3137 ∨ b = 3138 ∨ b = 3139 ∨ b = 3140 ∨ b = 3141 ∨ b = 3142 ∨ b = 3143 ∨ b = 3144 ∨ b = 3145 ∨ b = 3146 ∨ b = 3147 ∨ b = 3148 ∨ b = 3149 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3136
  · exact block_3137
  · exact block_3138
  · exact block_3139
  · exact block_3140
  · exact block_3141
  · exact block_3142
  · exact block_3143
  · exact block_3144
  · exact block_3145
  · exact block_3146
  · exact block_3147
  · exact block_3148
  · exact block_3149

end BFAsymptotic.ExactNode.CachedNode22
