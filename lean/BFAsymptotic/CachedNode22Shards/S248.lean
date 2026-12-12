import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3472 : block 3472 = true := by decide +kernel
private theorem block_3473 : block 3473 = true := by decide +kernel
private theorem block_3474 : block 3474 = true := by decide +kernel
private theorem block_3475 : block 3475 = true := by decide +kernel
private theorem block_3476 : block 3476 = true := by decide +kernel
private theorem block_3477 : block 3477 = true := by decide +kernel
private theorem block_3478 : block 3478 = true := by decide +kernel
private theorem block_3479 : block 3479 = true := by decide +kernel
private theorem block_3480 : block 3480 = true := by decide +kernel
private theorem block_3481 : block 3481 = true := by decide +kernel
private theorem block_3482 : block 3482 = true := by decide +kernel
private theorem block_3483 : block 3483 = true := by decide +kernel
private theorem block_3484 : block 3484 = true := by decide +kernel
private theorem block_3485 : block 3485 = true := by decide +kernel

theorem checked_S248 (b : ℕ) (hl : 3472 ≤ b) (hh : b < 3486) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3472 ∨ b = 3473 ∨ b = 3474 ∨ b = 3475 ∨ b = 3476 ∨ b = 3477 ∨ b = 3478 ∨ b = 3479 ∨ b = 3480 ∨ b = 3481 ∨ b = 3482 ∨ b = 3483 ∨ b = 3484 ∨ b = 3485 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3472
  · exact block_3473
  · exact block_3474
  · exact block_3475
  · exact block_3476
  · exact block_3477
  · exact block_3478
  · exact block_3479
  · exact block_3480
  · exact block_3481
  · exact block_3482
  · exact block_3483
  · exact block_3484
  · exact block_3485

end BFAsymptotic.ExactNode.CachedNode22
