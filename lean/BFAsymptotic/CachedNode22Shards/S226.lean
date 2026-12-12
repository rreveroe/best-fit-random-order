import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3164 : block 3164 = true := by decide +kernel
private theorem block_3165 : block 3165 = true := by decide +kernel
private theorem block_3166 : block 3166 = true := by decide +kernel
private theorem block_3167 : block 3167 = true := by decide +kernel
private theorem block_3168 : block 3168 = true := by decide +kernel
private theorem block_3169 : block 3169 = true := by decide +kernel
private theorem block_3170 : block 3170 = true := by decide +kernel
private theorem block_3171 : block 3171 = true := by decide +kernel
private theorem block_3172 : block 3172 = true := by decide +kernel
private theorem block_3173 : block 3173 = true := by decide +kernel
private theorem block_3174 : block 3174 = true := by decide +kernel
private theorem block_3175 : block 3175 = true := by decide +kernel
private theorem block_3176 : block 3176 = true := by decide +kernel
private theorem block_3177 : block 3177 = true := by decide +kernel

theorem checked_S226 (b : ℕ) (hl : 3164 ≤ b) (hh : b < 3178) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3164 ∨ b = 3165 ∨ b = 3166 ∨ b = 3167 ∨ b = 3168 ∨ b = 3169 ∨ b = 3170 ∨ b = 3171 ∨ b = 3172 ∨ b = 3173 ∨ b = 3174 ∨ b = 3175 ∨ b = 3176 ∨ b = 3177 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3164
  · exact block_3165
  · exact block_3166
  · exact block_3167
  · exact block_3168
  · exact block_3169
  · exact block_3170
  · exact block_3171
  · exact block_3172
  · exact block_3173
  · exact block_3174
  · exact block_3175
  · exact block_3176
  · exact block_3177

end BFAsymptotic.ExactNode.CachedNode22
