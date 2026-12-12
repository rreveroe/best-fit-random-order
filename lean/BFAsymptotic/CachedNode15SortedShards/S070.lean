import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_490 : block 490 = true := by decide +kernel
private theorem block_491 : block 491 = true := by decide +kernel
private theorem block_492 : block 492 = true := by decide +kernel
private theorem block_493 : block 493 = true := by decide +kernel
private theorem block_494 : block 494 = true := by decide +kernel
private theorem block_495 : block 495 = true := by decide +kernel
private theorem block_496 : block 496 = true := by decide +kernel

theorem checked_S070 (b : ℕ) (hl : 490 ≤ b) (hh : b < 497) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 490 ∨ b = 491 ∨ b = 492 ∨ b = 493 ∨ b = 494 ∨ b = 495 ∨ b = 496 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_490
  · exact block_491
  · exact block_492
  · exact block_493
  · exact block_494
  · exact block_495
  · exact block_496

end BFAsymptotic.ExactNode.CachedNode15Sorted
