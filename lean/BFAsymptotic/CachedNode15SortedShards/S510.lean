import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3570 : block 3570 = true := by decide +kernel
private theorem block_3571 : block 3571 = true := by decide +kernel
private theorem block_3572 : block 3572 = true := by decide +kernel
private theorem block_3573 : block 3573 = true := by decide +kernel
private theorem block_3574 : block 3574 = true := by decide +kernel
private theorem block_3575 : block 3575 = true := by decide +kernel
private theorem block_3576 : block 3576 = true := by decide +kernel

theorem checked_S510 (b : ℕ) (hl : 3570 ≤ b) (hh : b < 3577) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3570 ∨ b = 3571 ∨ b = 3572 ∨ b = 3573 ∨ b = 3574 ∨ b = 3575 ∨ b = 3576 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3570
  · exact block_3571
  · exact block_3572
  · exact block_3573
  · exact block_3574
  · exact block_3575
  · exact block_3576

end BFAsymptotic.ExactNode.CachedNode15Sorted
