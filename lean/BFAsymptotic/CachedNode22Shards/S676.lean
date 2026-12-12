import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9464 : block 9464 = true := by decide +kernel
private theorem block_9465 : block 9465 = true := by decide +kernel
private theorem block_9466 : block 9466 = true := by decide +kernel
private theorem block_9467 : block 9467 = true := by decide +kernel
private theorem block_9468 : block 9468 = true := by decide +kernel
private theorem block_9469 : block 9469 = true := by decide +kernel
private theorem block_9470 : block 9470 = true := by decide +kernel
private theorem block_9471 : block 9471 = true := by decide +kernel
private theorem block_9472 : block 9472 = true := by decide +kernel
private theorem block_9473 : block 9473 = true := by decide +kernel
private theorem block_9474 : block 9474 = true := by decide +kernel
private theorem block_9475 : block 9475 = true := by decide +kernel
private theorem block_9476 : block 9476 = true := by decide +kernel
private theorem block_9477 : block 9477 = true := by decide +kernel

theorem checked_S676 (b : ℕ) (hl : 9464 ≤ b) (hh : b < 9478) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9464 ∨ b = 9465 ∨ b = 9466 ∨ b = 9467 ∨ b = 9468 ∨ b = 9469 ∨ b = 9470 ∨ b = 9471 ∨ b = 9472 ∨ b = 9473 ∨ b = 9474 ∨ b = 9475 ∨ b = 9476 ∨ b = 9477 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9464
  · exact block_9465
  · exact block_9466
  · exact block_9467
  · exact block_9468
  · exact block_9469
  · exact block_9470
  · exact block_9471
  · exact block_9472
  · exact block_9473
  · exact block_9474
  · exact block_9475
  · exact block_9476
  · exact block_9477

end BFAsymptotic.ExactNode.CachedNode22
