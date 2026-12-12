import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3395 : block 3395 = true := by decide +kernel
private theorem block_3396 : block 3396 = true := by decide +kernel
private theorem block_3397 : block 3397 = true := by decide +kernel
private theorem block_3398 : block 3398 = true := by decide +kernel
private theorem block_3399 : block 3399 = true := by decide +kernel
private theorem block_3400 : block 3400 = true := by decide +kernel
private theorem block_3401 : block 3401 = true := by decide +kernel

theorem checked_S485 (b : ℕ) (hl : 3395 ≤ b) (hh : b < 3402) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3395 ∨ b = 3396 ∨ b = 3397 ∨ b = 3398 ∨ b = 3399 ∨ b = 3400 ∨ b = 3401 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3395
  · exact block_3396
  · exact block_3397
  · exact block_3398
  · exact block_3399
  · exact block_3400
  · exact block_3401

end BFAsymptotic.ExactNode.CachedNode15Sorted
