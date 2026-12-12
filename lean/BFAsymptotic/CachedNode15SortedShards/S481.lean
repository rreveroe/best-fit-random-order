import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3367 : block 3367 = true := by decide +kernel
private theorem block_3368 : block 3368 = true := by decide +kernel
private theorem block_3369 : block 3369 = true := by decide +kernel
private theorem block_3370 : block 3370 = true := by decide +kernel
private theorem block_3371 : block 3371 = true := by decide +kernel
private theorem block_3372 : block 3372 = true := by decide +kernel
private theorem block_3373 : block 3373 = true := by decide +kernel

theorem checked_S481 (b : ℕ) (hl : 3367 ≤ b) (hh : b < 3374) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3367 ∨ b = 3368 ∨ b = 3369 ∨ b = 3370 ∨ b = 3371 ∨ b = 3372 ∨ b = 3373 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3367
  · exact block_3368
  · exact block_3369
  · exact block_3370
  · exact block_3371
  · exact block_3372
  · exact block_3373

end BFAsymptotic.ExactNode.CachedNode15Sorted
