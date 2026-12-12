import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_486 : block 486 = true := by decide +kernel
private theorem block_487 : block 487 = true := by decide +kernel
private theorem block_488 : block 488 = true := by decide +kernel
private theorem block_489 : block 489 = true := by decide +kernel
private theorem block_490 : block 490 = true := by decide +kernel
private theorem block_491 : block 491 = true := by decide +kernel
private theorem block_492 : block 492 = true := by decide +kernel
private theorem block_493 : block 493 = true := by decide +kernel
private theorem block_494 : block 494 = true := by decide +kernel

theorem checked_S054 (b : ℕ) (hl : 486 ≤ b) (hh : b < 495) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 486 ∨ b = 487 ∨ b = 488 ∨ b = 489 ∨ b = 490 ∨ b = 491 ∨ b = 492 ∨ b = 493 ∨ b = 494 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_486
  · exact block_487
  · exact block_488
  · exact block_489
  · exact block_490
  · exact block_491
  · exact block_492
  · exact block_493
  · exact block_494

end BFAsymptotic.ExactNode.CachedNode16
