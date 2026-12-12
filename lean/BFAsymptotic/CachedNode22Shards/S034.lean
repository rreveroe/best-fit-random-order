import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_476 : block 476 = true := by decide +kernel
private theorem block_477 : block 477 = true := by decide +kernel
private theorem block_478 : block 478 = true := by decide +kernel
private theorem block_479 : block 479 = true := by decide +kernel
private theorem block_480 : block 480 = true := by decide +kernel
private theorem block_481 : block 481 = true := by decide +kernel
private theorem block_482 : block 482 = true := by decide +kernel
private theorem block_483 : block 483 = true := by decide +kernel
private theorem block_484 : block 484 = true := by decide +kernel
private theorem block_485 : block 485 = true := by decide +kernel
private theorem block_486 : block 486 = true := by decide +kernel
private theorem block_487 : block 487 = true := by decide +kernel
private theorem block_488 : block 488 = true := by decide +kernel
private theorem block_489 : block 489 = true := by decide +kernel

theorem checked_S034 (b : ℕ) (hl : 476 ≤ b) (hh : b < 490) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 476 ∨ b = 477 ∨ b = 478 ∨ b = 479 ∨ b = 480 ∨ b = 481 ∨ b = 482 ∨ b = 483 ∨ b = 484 ∨ b = 485 ∨ b = 486 ∨ b = 487 ∨ b = 488 ∨ b = 489 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_476
  · exact block_477
  · exact block_478
  · exact block_479
  · exact block_480
  · exact block_481
  · exact block_482
  · exact block_483
  · exact block_484
  · exact block_485
  · exact block_486
  · exact block_487
  · exact block_488
  · exact block_489

end BFAsymptotic.ExactNode.CachedNode22
