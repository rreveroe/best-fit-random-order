import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3346 : block 3346 = true := by decide +kernel
private theorem block_3347 : block 3347 = true := by decide +kernel
private theorem block_3348 : block 3348 = true := by decide +kernel
private theorem block_3349 : block 3349 = true := by decide +kernel
private theorem block_3350 : block 3350 = true := by decide +kernel
private theorem block_3351 : block 3351 = true := by decide +kernel
private theorem block_3352 : block 3352 = true := by decide +kernel

theorem checked_S478 (b : ℕ) (hl : 3346 ≤ b) (hh : b < 3353) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3346 ∨ b = 3347 ∨ b = 3348 ∨ b = 3349 ∨ b = 3350 ∨ b = 3351 ∨ b = 3352 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3346
  · exact block_3347
  · exact block_3348
  · exact block_3349
  · exact block_3350
  · exact block_3351
  · exact block_3352

end BFAsymptotic.ExactNode.CachedNode15Sorted
