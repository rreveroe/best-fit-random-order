import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3492 : block 3492 = true := by decide +kernel
private theorem block_3493 : block 3493 = true := by decide +kernel
private theorem block_3494 : block 3494 = true := by decide +kernel
private theorem block_3495 : block 3495 = true := by decide +kernel
private theorem block_3496 : block 3496 = true := by decide +kernel
private theorem block_3497 : block 3497 = true := by decide +kernel
private theorem block_3498 : block 3498 = true := by decide +kernel
private theorem block_3499 : block 3499 = true := by decide +kernel
private theorem block_3500 : block 3500 = true := by decide +kernel

theorem checked_S388 (b : ℕ) (hl : 3492 ≤ b) (hh : b < 3501) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3492 ∨ b = 3493 ∨ b = 3494 ∨ b = 3495 ∨ b = 3496 ∨ b = 3497 ∨ b = 3498 ∨ b = 3499 ∨ b = 3500 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3492
  · exact block_3493
  · exact block_3494
  · exact block_3495
  · exact block_3496
  · exact block_3497
  · exact block_3498
  · exact block_3499
  · exact block_3500

end BFAsymptotic.ExactNode.CachedNode16
