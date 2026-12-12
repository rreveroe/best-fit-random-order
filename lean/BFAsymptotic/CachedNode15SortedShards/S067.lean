import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_469 : block 469 = true := by decide +kernel
private theorem block_470 : block 470 = true := by decide +kernel
private theorem block_471 : block 471 = true := by decide +kernel
private theorem block_472 : block 472 = true := by decide +kernel
private theorem block_473 : block 473 = true := by decide +kernel
private theorem block_474 : block 474 = true := by decide +kernel
private theorem block_475 : block 475 = true := by decide +kernel

theorem checked_S067 (b : ℕ) (hl : 469 ≤ b) (hh : b < 476) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 469 ∨ b = 470 ∨ b = 471 ∨ b = 472 ∨ b = 473 ∨ b = 474 ∨ b = 475 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_469
  · exact block_470
  · exact block_471
  · exact block_472
  · exact block_473
  · exact block_474
  · exact block_475

end BFAsymptotic.ExactNode.CachedNode15Sorted
