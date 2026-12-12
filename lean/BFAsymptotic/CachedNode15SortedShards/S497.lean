import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3479 : block 3479 = true := by decide +kernel
private theorem block_3480 : block 3480 = true := by decide +kernel
private theorem block_3481 : block 3481 = true := by decide +kernel
private theorem block_3482 : block 3482 = true := by decide +kernel
private theorem block_3483 : block 3483 = true := by decide +kernel
private theorem block_3484 : block 3484 = true := by decide +kernel
private theorem block_3485 : block 3485 = true := by decide +kernel

theorem checked_S497 (b : ℕ) (hl : 3479 ≤ b) (hh : b < 3486) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3479 ∨ b = 3480 ∨ b = 3481 ∨ b = 3482 ∨ b = 3483 ∨ b = 3484 ∨ b = 3485 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3479
  · exact block_3480
  · exact block_3481
  · exact block_3482
  · exact block_3483
  · exact block_3484
  · exact block_3485

end BFAsymptotic.ExactNode.CachedNode15Sorted
