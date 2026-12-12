import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_434 : block 434 = true := by decide +kernel
private theorem block_435 : block 435 = true := by decide +kernel
private theorem block_436 : block 436 = true := by decide +kernel
private theorem block_437 : block 437 = true := by decide +kernel
private theorem block_438 : block 438 = true := by decide +kernel
private theorem block_439 : block 439 = true := by decide +kernel
private theorem block_440 : block 440 = true := by decide +kernel

theorem checked_S062 (b : ℕ) (hl : 434 ≤ b) (hh : b < 441) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 434 ∨ b = 435 ∨ b = 436 ∨ b = 437 ∨ b = 438 ∨ b = 439 ∨ b = 440 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_434
  · exact block_435
  · exact block_436
  · exact block_437
  · exact block_438
  · exact block_439
  · exact block_440

end BFAsymptotic.ExactNode.CachedNode15Sorted
