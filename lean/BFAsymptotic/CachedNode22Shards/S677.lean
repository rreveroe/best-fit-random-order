import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9478 : block 9478 = true := by decide +kernel
private theorem block_9479 : block 9479 = true := by decide +kernel
private theorem block_9480 : block 9480 = true := by decide +kernel
private theorem block_9481 : block 9481 = true := by decide +kernel
private theorem block_9482 : block 9482 = true := by decide +kernel
private theorem block_9483 : block 9483 = true := by decide +kernel
private theorem block_9484 : block 9484 = true := by decide +kernel
private theorem block_9485 : block 9485 = true := by decide +kernel
private theorem block_9486 : block 9486 = true := by decide +kernel
private theorem block_9487 : block 9487 = true := by decide +kernel
private theorem block_9488 : block 9488 = true := by decide +kernel
private theorem block_9489 : block 9489 = true := by decide +kernel
private theorem block_9490 : block 9490 = true := by decide +kernel
private theorem block_9491 : block 9491 = true := by decide +kernel

theorem checked_S677 (b : ℕ) (hl : 9478 ≤ b) (hh : b < 9492) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9478 ∨ b = 9479 ∨ b = 9480 ∨ b = 9481 ∨ b = 9482 ∨ b = 9483 ∨ b = 9484 ∨ b = 9485 ∨ b = 9486 ∨ b = 9487 ∨ b = 9488 ∨ b = 9489 ∨ b = 9490 ∨ b = 9491 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9478
  · exact block_9479
  · exact block_9480
  · exact block_9481
  · exact block_9482
  · exact block_9483
  · exact block_9484
  · exact block_9485
  · exact block_9486
  · exact block_9487
  · exact block_9488
  · exact block_9489
  · exact block_9490
  · exact block_9491

end BFAsymptotic.ExactNode.CachedNode22
