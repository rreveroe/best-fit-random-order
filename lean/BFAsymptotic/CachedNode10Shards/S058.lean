import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_464 : block 464 = true := by decide +kernel
private theorem block_465 : block 465 = true := by decide +kernel
private theorem block_466 : block 466 = true := by decide +kernel
private theorem block_467 : block 467 = true := by decide +kernel
private theorem block_468 : block 468 = true := by decide +kernel
private theorem block_469 : block 469 = true := by decide +kernel
private theorem block_470 : block 470 = true := by decide +kernel
private theorem block_471 : block 471 = true := by decide +kernel

theorem checked_S058 (b : ℕ) (hl : 464 ≤ b) (hh : b < 472) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 464 ∨ b = 465 ∨ b = 466 ∨ b = 467 ∨ b = 468 ∨ b = 469 ∨ b = 470 ∨ b = 471 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_464
  · exact block_465
  · exact block_466
  · exact block_467
  · exact block_468
  · exact block_469
  · exact block_470
  · exact block_471

end BFAsymptotic.ExactNode.CachedNode10
