import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_364 : block 364 = true := by decide +kernel
private theorem block_365 : block 365 = true := by decide +kernel
private theorem block_366 : block 366 = true := by decide +kernel
private theorem block_367 : block 367 = true := by decide +kernel
private theorem block_368 : block 368 = true := by decide +kernel
private theorem block_369 : block 369 = true := by decide +kernel
private theorem block_370 : block 370 = true := by decide +kernel

theorem checked_S052 (b : ℕ) (hl : 364 ≤ b) (hh : b < 371) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 364 ∨ b = 365 ∨ b = 366 ∨ b = 367 ∨ b = 368 ∨ b = 369 ∨ b = 370 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_364
  · exact block_365
  · exact block_366
  · exact block_367
  · exact block_368
  · exact block_369
  · exact block_370

end BFAsymptotic.ExactNode.CachedNode15Sorted
