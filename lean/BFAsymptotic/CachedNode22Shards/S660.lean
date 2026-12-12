import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9240 : block 9240 = true := by decide +kernel
private theorem block_9241 : block 9241 = true := by decide +kernel
private theorem block_9242 : block 9242 = true := by decide +kernel
private theorem block_9243 : block 9243 = true := by decide +kernel
private theorem block_9244 : block 9244 = true := by decide +kernel
private theorem block_9245 : block 9245 = true := by decide +kernel
private theorem block_9246 : block 9246 = true := by decide +kernel
private theorem block_9247 : block 9247 = true := by decide +kernel
private theorem block_9248 : block 9248 = true := by decide +kernel
private theorem block_9249 : block 9249 = true := by decide +kernel
private theorem block_9250 : block 9250 = true := by decide +kernel
private theorem block_9251 : block 9251 = true := by decide +kernel
private theorem block_9252 : block 9252 = true := by decide +kernel
private theorem block_9253 : block 9253 = true := by decide +kernel

theorem checked_S660 (b : ℕ) (hl : 9240 ≤ b) (hh : b < 9254) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9240 ∨ b = 9241 ∨ b = 9242 ∨ b = 9243 ∨ b = 9244 ∨ b = 9245 ∨ b = 9246 ∨ b = 9247 ∨ b = 9248 ∨ b = 9249 ∨ b = 9250 ∨ b = 9251 ∨ b = 9252 ∨ b = 9253 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9240
  · exact block_9241
  · exact block_9242
  · exact block_9243
  · exact block_9244
  · exact block_9245
  · exact block_9246
  · exact block_9247
  · exact block_9248
  · exact block_9249
  · exact block_9250
  · exact block_9251
  · exact block_9252
  · exact block_9253

end BFAsymptotic.ExactNode.CachedNode22
