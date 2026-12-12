import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3285 : block 3285 = true := by decide +kernel
private theorem block_3286 : block 3286 = true := by decide +kernel
private theorem block_3287 : block 3287 = true := by decide +kernel
private theorem block_3288 : block 3288 = true := by decide +kernel
private theorem block_3289 : block 3289 = true := by decide +kernel
private theorem block_3290 : block 3290 = true := by decide +kernel
private theorem block_3291 : block 3291 = true := by decide +kernel
private theorem block_3292 : block 3292 = true := by decide +kernel
private theorem block_3293 : block 3293 = true := by decide +kernel

theorem checked_S365 (b : ℕ) (hl : 3285 ≤ b) (hh : b < 3294) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3285 ∨ b = 3286 ∨ b = 3287 ∨ b = 3288 ∨ b = 3289 ∨ b = 3290 ∨ b = 3291 ∨ b = 3292 ∨ b = 3293 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3285
  · exact block_3286
  · exact block_3287
  · exact block_3288
  · exact block_3289
  · exact block_3290
  · exact block_3291
  · exact block_3292
  · exact block_3293

end BFAsymptotic.ExactNode.CachedNode16
