import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2492 : block 2492 = true := by decide +kernel
private theorem block_2493 : block 2493 = true := by decide +kernel
private theorem block_2494 : block 2494 = true := by decide +kernel
private theorem block_2495 : block 2495 = true := by decide +kernel
private theorem block_2496 : block 2496 = true := by decide +kernel
private theorem block_2497 : block 2497 = true := by decide +kernel
private theorem block_2498 : block 2498 = true := by decide +kernel

theorem checked_S356 (b : ℕ) (hl : 2492 ≤ b) (hh : b < 2499) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2492 ∨ b = 2493 ∨ b = 2494 ∨ b = 2495 ∨ b = 2496 ∨ b = 2497 ∨ b = 2498 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2492
  · exact block_2493
  · exact block_2494
  · exact block_2495
  · exact block_2496
  · exact block_2497
  · exact block_2498

end BFAsymptotic.ExactNode.CachedNode15Sorted
