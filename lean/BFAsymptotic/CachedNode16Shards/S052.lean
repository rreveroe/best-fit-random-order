import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_468 : block 468 = true := by decide +kernel
private theorem block_469 : block 469 = true := by decide +kernel
private theorem block_470 : block 470 = true := by decide +kernel
private theorem block_471 : block 471 = true := by decide +kernel
private theorem block_472 : block 472 = true := by decide +kernel
private theorem block_473 : block 473 = true := by decide +kernel
private theorem block_474 : block 474 = true := by decide +kernel
private theorem block_475 : block 475 = true := by decide +kernel
private theorem block_476 : block 476 = true := by decide +kernel

theorem checked_S052 (b : ℕ) (hl : 468 ≤ b) (hh : b < 477) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 468 ∨ b = 469 ∨ b = 470 ∨ b = 471 ∨ b = 472 ∨ b = 473 ∨ b = 474 ∨ b = 475 ∨ b = 476 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_468
  · exact block_469
  · exact block_470
  · exact block_471
  · exact block_472
  · exact block_473
  · exact block_474
  · exact block_475
  · exact block_476

end BFAsymptotic.ExactNode.CachedNode16
