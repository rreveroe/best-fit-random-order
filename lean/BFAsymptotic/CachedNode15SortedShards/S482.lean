import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3374 : block 3374 = true := by decide +kernel
private theorem block_3375 : block 3375 = true := by decide +kernel
private theorem block_3376 : block 3376 = true := by decide +kernel
private theorem block_3377 : block 3377 = true := by decide +kernel
private theorem block_3378 : block 3378 = true := by decide +kernel
private theorem block_3379 : block 3379 = true := by decide +kernel
private theorem block_3380 : block 3380 = true := by decide +kernel

theorem checked_S482 (b : ℕ) (hl : 3374 ≤ b) (hh : b < 3381) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3374 ∨ b = 3375 ∨ b = 3376 ∨ b = 3377 ∨ b = 3378 ∨ b = 3379 ∨ b = 3380 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3374
  · exact block_3375
  · exact block_3376
  · exact block_3377
  · exact block_3378
  · exact block_3379
  · exact block_3380

end BFAsymptotic.ExactNode.CachedNode15Sorted
