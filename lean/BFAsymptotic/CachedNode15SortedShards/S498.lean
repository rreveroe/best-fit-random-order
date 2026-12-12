import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3486 : block 3486 = true := by decide +kernel
private theorem block_3487 : block 3487 = true := by decide +kernel
private theorem block_3488 : block 3488 = true := by decide +kernel
private theorem block_3489 : block 3489 = true := by decide +kernel
private theorem block_3490 : block 3490 = true := by decide +kernel
private theorem block_3491 : block 3491 = true := by decide +kernel
private theorem block_3492 : block 3492 = true := by decide +kernel

theorem checked_S498 (b : ℕ) (hl : 3486 ≤ b) (hh : b < 3493) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3486 ∨ b = 3487 ∨ b = 3488 ∨ b = 3489 ∨ b = 3490 ∨ b = 3491 ∨ b = 3492 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3486
  · exact block_3487
  · exact block_3488
  · exact block_3489
  · exact block_3490
  · exact block_3491
  · exact block_3492

end BFAsymptotic.ExactNode.CachedNode15Sorted
