import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3402 : block 3402 = true := by decide +kernel
private theorem block_3403 : block 3403 = true := by decide +kernel
private theorem block_3404 : block 3404 = true := by decide +kernel
private theorem block_3405 : block 3405 = true := by decide +kernel
private theorem block_3406 : block 3406 = true := by decide +kernel
private theorem block_3407 : block 3407 = true := by decide +kernel
private theorem block_3408 : block 3408 = true := by decide +kernel
private theorem block_3409 : block 3409 = true := by decide +kernel
private theorem block_3410 : block 3410 = true := by decide +kernel

theorem checked_S378 (b : ℕ) (hl : 3402 ≤ b) (hh : b < 3411) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3402 ∨ b = 3403 ∨ b = 3404 ∨ b = 3405 ∨ b = 3406 ∨ b = 3407 ∨ b = 3408 ∨ b = 3409 ∨ b = 3410 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3402
  · exact block_3403
  · exact block_3404
  · exact block_3405
  · exact block_3406
  · exact block_3407
  · exact block_3408
  · exact block_3409
  · exact block_3410

end BFAsymptotic.ExactNode.CachedNode16
