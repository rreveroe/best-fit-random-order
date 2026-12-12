import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3542 : block 3542 = true := by decide +kernel
private theorem block_3543 : block 3543 = true := by decide +kernel
private theorem block_3544 : block 3544 = true := by decide +kernel
private theorem block_3545 : block 3545 = true := by decide +kernel
private theorem block_3546 : block 3546 = true := by decide +kernel
private theorem block_3547 : block 3547 = true := by decide +kernel
private theorem block_3548 : block 3548 = true := by decide +kernel

theorem checked_S506 (b : ℕ) (hl : 3542 ≤ b) (hh : b < 3549) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3542 ∨ b = 3543 ∨ b = 3544 ∨ b = 3545 ∨ b = 3546 ∨ b = 3547 ∨ b = 3548 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3542
  · exact block_3543
  · exact block_3544
  · exact block_3545
  · exact block_3546
  · exact block_3547
  · exact block_3548

end BFAsymptotic.ExactNode.CachedNode15Sorted
