import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3486 : block 3486 = true := by decide +kernel
private theorem block_3487 : block 3487 = true := by decide +kernel
private theorem block_3488 : block 3488 = true := by decide +kernel
private theorem block_3489 : block 3489 = true := by decide +kernel
private theorem block_3490 : block 3490 = true := by decide +kernel
private theorem block_3491 : block 3491 = true := by decide +kernel
private theorem block_3492 : block 3492 = true := by decide +kernel
private theorem block_3493 : block 3493 = true := by decide +kernel
private theorem block_3494 : block 3494 = true := by decide +kernel
private theorem block_3495 : block 3495 = true := by decide +kernel
private theorem block_3496 : block 3496 = true := by decide +kernel
private theorem block_3497 : block 3497 = true := by decide +kernel
private theorem block_3498 : block 3498 = true := by decide +kernel
private theorem block_3499 : block 3499 = true := by decide +kernel

theorem checked_S249 (b : ℕ) (hl : 3486 ≤ b) (hh : b < 3500) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3486 ∨ b = 3487 ∨ b = 3488 ∨ b = 3489 ∨ b = 3490 ∨ b = 3491 ∨ b = 3492 ∨ b = 3493 ∨ b = 3494 ∨ b = 3495 ∨ b = 3496 ∨ b = 3497 ∨ b = 3498 ∨ b = 3499 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3486
  · exact block_3487
  · exact block_3488
  · exact block_3489
  · exact block_3490
  · exact block_3491
  · exact block_3492
  · exact block_3493
  · exact block_3494
  · exact block_3495
  · exact block_3496
  · exact block_3497
  · exact block_3498
  · exact block_3499

end BFAsymptotic.ExactNode.CachedNode22
