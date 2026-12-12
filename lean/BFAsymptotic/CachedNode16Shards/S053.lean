import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_477 : block 477 = true := by decide +kernel
private theorem block_478 : block 478 = true := by decide +kernel
private theorem block_479 : block 479 = true := by decide +kernel
private theorem block_480 : block 480 = true := by decide +kernel
private theorem block_481 : block 481 = true := by decide +kernel
private theorem block_482 : block 482 = true := by decide +kernel
private theorem block_483 : block 483 = true := by decide +kernel
private theorem block_484 : block 484 = true := by decide +kernel
private theorem block_485 : block 485 = true := by decide +kernel

theorem checked_S053 (b : ℕ) (hl : 477 ≤ b) (hh : b < 486) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 477 ∨ b = 478 ∨ b = 479 ∨ b = 480 ∨ b = 481 ∨ b = 482 ∨ b = 483 ∨ b = 484 ∨ b = 485 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_477
  · exact block_478
  · exact block_479
  · exact block_480
  · exact block_481
  · exact block_482
  · exact block_483
  · exact block_484
  · exact block_485

end BFAsymptotic.ExactNode.CachedNode16
