import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2667 : block 2667 = true := by decide +kernel
private theorem block_2668 : block 2668 = true := by decide +kernel
private theorem block_2669 : block 2669 = true := by decide +kernel
private theorem block_2670 : block 2670 = true := by decide +kernel
private theorem block_2671 : block 2671 = true := by decide +kernel
private theorem block_2672 : block 2672 = true := by decide +kernel
private theorem block_2673 : block 2673 = true := by decide +kernel

theorem checked_S381 (b : ℕ) (hl : 2667 ≤ b) (hh : b < 2674) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2667 ∨ b = 2668 ∨ b = 2669 ∨ b = 2670 ∨ b = 2671 ∨ b = 2672 ∨ b = 2673 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2667
  · exact block_2668
  · exact block_2669
  · exact block_2670
  · exact block_2671
  · exact block_2672
  · exact block_2673

end BFAsymptotic.ExactNode.CachedNode15Sorted
