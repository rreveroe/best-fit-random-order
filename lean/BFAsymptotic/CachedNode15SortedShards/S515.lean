import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3605 : block 3605 = true := by decide +kernel
private theorem block_3606 : block 3606 = true := by decide +kernel
private theorem block_3607 : block 3607 = true := by decide +kernel
private theorem block_3608 : block 3608 = true := by decide +kernel
private theorem block_3609 : block 3609 = true := by decide +kernel
private theorem block_3610 : block 3610 = true := by decide +kernel
private theorem block_3611 : block 3611 = true := by decide +kernel

theorem checked_S515 (b : ℕ) (hl : 3605 ≤ b) (hh : b < 3612) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3605 ∨ b = 3606 ∨ b = 3607 ∨ b = 3608 ∨ b = 3609 ∨ b = 3610 ∨ b = 3611 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3605
  · exact block_3606
  · exact block_3607
  · exact block_3608
  · exact block_3609
  · exact block_3610
  · exact block_3611

end BFAsymptotic.ExactNode.CachedNode15Sorted
