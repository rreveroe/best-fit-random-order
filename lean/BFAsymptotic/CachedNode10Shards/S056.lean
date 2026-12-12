import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_448 : block 448 = true := by decide +kernel
private theorem block_449 : block 449 = true := by decide +kernel
private theorem block_450 : block 450 = true := by decide +kernel
private theorem block_451 : block 451 = true := by decide +kernel
private theorem block_452 : block 452 = true := by decide +kernel
private theorem block_453 : block 453 = true := by decide +kernel
private theorem block_454 : block 454 = true := by decide +kernel
private theorem block_455 : block 455 = true := by decide +kernel

theorem checked_S056 (b : ℕ) (hl : 448 ≤ b) (hh : b < 456) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 448 ∨ b = 449 ∨ b = 450 ∨ b = 451 ∨ b = 452 ∨ b = 453 ∨ b = 454 ∨ b = 455 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_448
  · exact block_449
  · exact block_450
  · exact block_451
  · exact block_452
  · exact block_453
  · exact block_454
  · exact block_455

end BFAsymptotic.ExactNode.CachedNode10
