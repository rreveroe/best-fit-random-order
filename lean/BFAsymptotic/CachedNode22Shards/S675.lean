import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9450 : block 9450 = true := by decide +kernel
private theorem block_9451 : block 9451 = true := by decide +kernel
private theorem block_9452 : block 9452 = true := by decide +kernel
private theorem block_9453 : block 9453 = true := by decide +kernel
private theorem block_9454 : block 9454 = true := by decide +kernel
private theorem block_9455 : block 9455 = true := by decide +kernel
private theorem block_9456 : block 9456 = true := by decide +kernel
private theorem block_9457 : block 9457 = true := by decide +kernel
private theorem block_9458 : block 9458 = true := by decide +kernel
private theorem block_9459 : block 9459 = true := by decide +kernel
private theorem block_9460 : block 9460 = true := by decide +kernel
private theorem block_9461 : block 9461 = true := by decide +kernel
private theorem block_9462 : block 9462 = true := by decide +kernel
private theorem block_9463 : block 9463 = true := by decide +kernel

theorem checked_S675 (b : ℕ) (hl : 9450 ≤ b) (hh : b < 9464) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9450 ∨ b = 9451 ∨ b = 9452 ∨ b = 9453 ∨ b = 9454 ∨ b = 9455 ∨ b = 9456 ∨ b = 9457 ∨ b = 9458 ∨ b = 9459 ∨ b = 9460 ∨ b = 9461 ∨ b = 9462 ∨ b = 9463 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9450
  · exact block_9451
  · exact block_9452
  · exact block_9453
  · exact block_9454
  · exact block_9455
  · exact block_9456
  · exact block_9457
  · exact block_9458
  · exact block_9459
  · exact block_9460
  · exact block_9461
  · exact block_9462
  · exact block_9463

end BFAsymptotic.ExactNode.CachedNode22
