import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3423 : block 3423 = true := by decide +kernel
private theorem block_3424 : block 3424 = true := by decide +kernel
private theorem block_3425 : block 3425 = true := by decide +kernel
private theorem block_3426 : block 3426 = true := by decide +kernel
private theorem block_3427 : block 3427 = true := by decide +kernel
private theorem block_3428 : block 3428 = true := by decide +kernel
private theorem block_3429 : block 3429 = true := by decide +kernel

theorem checked_S489 (b : ℕ) (hl : 3423 ≤ b) (hh : b < 3430) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3423 ∨ b = 3424 ∨ b = 3425 ∨ b = 3426 ∨ b = 3427 ∨ b = 3428 ∨ b = 3429 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3423
  · exact block_3424
  · exact block_3425
  · exact block_3426
  · exact block_3427
  · exact block_3428
  · exact block_3429

end BFAsymptotic.ExactNode.CachedNode15Sorted
