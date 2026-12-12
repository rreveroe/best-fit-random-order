import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_665 : block 665 = true := by decide +kernel
private theorem block_666 : block 666 = true := by decide +kernel
private theorem block_667 : block 667 = true := by decide +kernel
private theorem block_668 : block 668 = true := by decide +kernel
private theorem block_669 : block 669 = true := by decide +kernel
private theorem block_670 : block 670 = true := by decide +kernel
private theorem block_671 : block 671 = true := by decide +kernel

theorem checked_S095 (b : ℕ) (hl : 665 ≤ b) (hh : b < 672) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 665 ∨ b = 666 ∨ b = 667 ∨ b = 668 ∨ b = 669 ∨ b = 670 ∨ b = 671 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_665
  · exact block_666
  · exact block_667
  · exact block_668
  · exact block_669
  · exact block_670
  · exact block_671

end BFAsymptotic.ExactNode.CachedNode15Sorted
