import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3276 : block 3276 = true := by decide +kernel
private theorem block_3277 : block 3277 = true := by decide +kernel
private theorem block_3278 : block 3278 = true := by decide +kernel
private theorem block_3279 : block 3279 = true := by decide +kernel
private theorem block_3280 : block 3280 = true := by decide +kernel
private theorem block_3281 : block 3281 = true := by decide +kernel
private theorem block_3282 : block 3282 = true := by decide +kernel
private theorem block_3283 : block 3283 = true := by decide +kernel
private theorem block_3284 : block 3284 = true := by decide +kernel
private theorem block_3285 : block 3285 = true := by decide +kernel
private theorem block_3286 : block 3286 = true := by decide +kernel
private theorem block_3287 : block 3287 = true := by decide +kernel
private theorem block_3288 : block 3288 = true := by decide +kernel
private theorem block_3289 : block 3289 = true := by decide +kernel

theorem checked_S234 (b : ℕ) (hl : 3276 ≤ b) (hh : b < 3290) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3276 ∨ b = 3277 ∨ b = 3278 ∨ b = 3279 ∨ b = 3280 ∨ b = 3281 ∨ b = 3282 ∨ b = 3283 ∨ b = 3284 ∨ b = 3285 ∨ b = 3286 ∨ b = 3287 ∨ b = 3288 ∨ b = 3289 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3276
  · exact block_3277
  · exact block_3278
  · exact block_3279
  · exact block_3280
  · exact block_3281
  · exact block_3282
  · exact block_3283
  · exact block_3284
  · exact block_3285
  · exact block_3286
  · exact block_3287
  · exact block_3288
  · exact block_3289

end BFAsymptotic.ExactNode.CachedNode22
