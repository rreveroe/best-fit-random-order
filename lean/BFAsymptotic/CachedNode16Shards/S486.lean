import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4374 : block 4374 = true := by decide +kernel
private theorem block_4375 : block 4375 = true := by decide +kernel
private theorem block_4376 : block 4376 = true := by decide +kernel
private theorem block_4377 : block 4377 = true := by decide +kernel
private theorem block_4378 : block 4378 = true := by decide +kernel
private theorem block_4379 : block 4379 = true := by decide +kernel
private theorem block_4380 : block 4380 = true := by decide +kernel
private theorem block_4381 : block 4381 = true := by decide +kernel
private theorem block_4382 : block 4382 = true := by decide +kernel

theorem checked_S486 (b : ℕ) (hl : 4374 ≤ b) (hh : b < 4383) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4374 ∨ b = 4375 ∨ b = 4376 ∨ b = 4377 ∨ b = 4378 ∨ b = 4379 ∨ b = 4380 ∨ b = 4381 ∨ b = 4382 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4374
  · exact block_4375
  · exact block_4376
  · exact block_4377
  · exact block_4378
  · exact block_4379
  · exact block_4380
  · exact block_4381
  · exact block_4382

end BFAsymptotic.ExactNode.CachedNode16
