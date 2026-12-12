import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3375 : block 3375 = true := by decide +kernel
private theorem block_3376 : block 3376 = true := by decide +kernel
private theorem block_3377 : block 3377 = true := by decide +kernel
private theorem block_3378 : block 3378 = true := by decide +kernel
private theorem block_3379 : block 3379 = true := by decide +kernel
private theorem block_3380 : block 3380 = true := by decide +kernel
private theorem block_3381 : block 3381 = true := by decide +kernel
private theorem block_3382 : block 3382 = true := by decide +kernel
private theorem block_3383 : block 3383 = true := by decide +kernel

theorem checked_S375 (b : ℕ) (hl : 3375 ≤ b) (hh : b < 3384) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3375 ∨ b = 3376 ∨ b = 3377 ∨ b = 3378 ∨ b = 3379 ∨ b = 3380 ∨ b = 3381 ∨ b = 3382 ∨ b = 3383 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3375
  · exact block_3376
  · exact block_3377
  · exact block_3378
  · exact block_3379
  · exact block_3380
  · exact block_3381
  · exact block_3382
  · exact block_3383

end BFAsymptotic.ExactNode.CachedNode16
