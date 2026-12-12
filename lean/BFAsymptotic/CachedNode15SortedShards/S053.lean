import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_371 : block 371 = true := by decide +kernel
private theorem block_372 : block 372 = true := by decide +kernel
private theorem block_373 : block 373 = true := by decide +kernel
private theorem block_374 : block 374 = true := by decide +kernel
private theorem block_375 : block 375 = true := by decide +kernel
private theorem block_376 : block 376 = true := by decide +kernel
private theorem block_377 : block 377 = true := by decide +kernel

theorem checked_S053 (b : ℕ) (hl : 371 ≤ b) (hh : b < 378) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 371 ∨ b = 372 ∨ b = 373 ∨ b = 374 ∨ b = 375 ∨ b = 376 ∨ b = 377 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_371
  · exact block_372
  · exact block_373
  · exact block_374
  · exact block_375
  · exact block_376
  · exact block_377

end BFAsymptotic.ExactNode.CachedNode15Sorted
