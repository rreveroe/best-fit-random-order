import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3290 : block 3290 = true := by decide +kernel
private theorem block_3291 : block 3291 = true := by decide +kernel
private theorem block_3292 : block 3292 = true := by decide +kernel
private theorem block_3293 : block 3293 = true := by decide +kernel
private theorem block_3294 : block 3294 = true := by decide +kernel
private theorem block_3295 : block 3295 = true := by decide +kernel
private theorem block_3296 : block 3296 = true := by decide +kernel

theorem checked_S470 (b : ℕ) (hl : 3290 ≤ b) (hh : b < 3297) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3290 ∨ b = 3291 ∨ b = 3292 ∨ b = 3293 ∨ b = 3294 ∨ b = 3295 ∨ b = 3296 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3290
  · exact block_3291
  · exact block_3292
  · exact block_3293
  · exact block_3294
  · exact block_3295
  · exact block_3296

end BFAsymptotic.ExactNode.CachedNode15Sorted
