import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3248 : block 3248 = true := by decide +kernel
private theorem block_3249 : block 3249 = true := by decide +kernel
private theorem block_3250 : block 3250 = true := by decide +kernel
private theorem block_3251 : block 3251 = true := by decide +kernel
private theorem block_3252 : block 3252 = true := by decide +kernel
private theorem block_3253 : block 3253 = true := by decide +kernel
private theorem block_3254 : block 3254 = true := by decide +kernel
private theorem block_3255 : block 3255 = true := by decide +kernel
private theorem block_3256 : block 3256 = true := by decide +kernel
private theorem block_3257 : block 3257 = true := by decide +kernel
private theorem block_3258 : block 3258 = true := by decide +kernel
private theorem block_3259 : block 3259 = true := by decide +kernel
private theorem block_3260 : block 3260 = true := by decide +kernel
private theorem block_3261 : block 3261 = true := by decide +kernel

theorem checked_S232 (b : ℕ) (hl : 3248 ≤ b) (hh : b < 3262) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3248 ∨ b = 3249 ∨ b = 3250 ∨ b = 3251 ∨ b = 3252 ∨ b = 3253 ∨ b = 3254 ∨ b = 3255 ∨ b = 3256 ∨ b = 3257 ∨ b = 3258 ∨ b = 3259 ∨ b = 3260 ∨ b = 3261 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3248
  · exact block_3249
  · exact block_3250
  · exact block_3251
  · exact block_3252
  · exact block_3253
  · exact block_3254
  · exact block_3255
  · exact block_3256
  · exact block_3257
  · exact block_3258
  · exact block_3259
  · exact block_3260
  · exact block_3261

end BFAsymptotic.ExactNode.CachedNode22
