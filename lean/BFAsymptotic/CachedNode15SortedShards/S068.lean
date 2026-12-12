import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S068 (b : ℕ) (hl : 476 ≤ b) (hh : b < 483) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 476 ∨ b = 477 ∨ b = 478 ∨ b = 479 ∨ b = 480 ∨ b = 481 ∨ b = 482 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_476
  · exact block_477
  · exact block_478
  · exact block_479
  · exact block_480
  · exact block_481
  · exact block_482

end BFAsymptotic.ExactNode.CachedNode15Sorted
