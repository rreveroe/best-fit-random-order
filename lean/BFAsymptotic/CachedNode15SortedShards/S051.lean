import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_357 : block 357 = true := by decide +kernel
private theorem block_358 : block 358 = true := by decide +kernel
private theorem block_359 : block 359 = true := by decide +kernel
private theorem block_360 : block 360 = true := by decide +kernel
private theorem block_361 : block 361 = true := by decide +kernel
private theorem block_362 : block 362 = true := by decide +kernel
private theorem block_363 : block 363 = true := by decide +kernel

theorem checked_S051 (b : ℕ) (hl : 357 ≤ b) (hh : b < 364) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 357 ∨ b = 358 ∨ b = 359 ∨ b = 360 ∨ b = 361 ∨ b = 362 ∨ b = 363 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_357
  · exact block_358
  · exact block_359
  · exact block_360
  · exact block_361
  · exact block_362
  · exact block_363

end BFAsymptotic.ExactNode.CachedNode15Sorted
