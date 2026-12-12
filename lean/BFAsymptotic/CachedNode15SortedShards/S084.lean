import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_588 : block 588 = true := by decide +kernel
private theorem block_589 : block 589 = true := by decide +kernel
private theorem block_590 : block 590 = true := by decide +kernel
private theorem block_591 : block 591 = true := by decide +kernel
private theorem block_592 : block 592 = true := by decide +kernel
private theorem block_593 : block 593 = true := by decide +kernel
private theorem block_594 : block 594 = true := by decide +kernel

theorem checked_S084 (b : ℕ) (hl : 588 ≤ b) (hh : b < 595) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 588 ∨ b = 589 ∨ b = 590 ∨ b = 591 ∨ b = 592 ∨ b = 593 ∨ b = 594 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_588
  · exact block_589
  · exact block_590
  · exact block_591
  · exact block_592
  · exact block_593
  · exact block_594

end BFAsymptotic.ExactNode.CachedNode15Sorted
