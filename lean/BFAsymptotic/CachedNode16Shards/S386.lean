import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3474 : block 3474 = true := by decide +kernel
private theorem block_3475 : block 3475 = true := by decide +kernel
private theorem block_3476 : block 3476 = true := by decide +kernel
private theorem block_3477 : block 3477 = true := by decide +kernel
private theorem block_3478 : block 3478 = true := by decide +kernel
private theorem block_3479 : block 3479 = true := by decide +kernel
private theorem block_3480 : block 3480 = true := by decide +kernel
private theorem block_3481 : block 3481 = true := by decide +kernel
private theorem block_3482 : block 3482 = true := by decide +kernel

theorem checked_S386 (b : ℕ) (hl : 3474 ≤ b) (hh : b < 3483) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3474 ∨ b = 3475 ∨ b = 3476 ∨ b = 3477 ∨ b = 3478 ∨ b = 3479 ∨ b = 3480 ∨ b = 3481 ∨ b = 3482 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3474
  · exact block_3475
  · exact block_3476
  · exact block_3477
  · exact block_3478
  · exact block_3479
  · exact block_3480
  · exact block_3481
  · exact block_3482

end BFAsymptotic.ExactNode.CachedNode16
