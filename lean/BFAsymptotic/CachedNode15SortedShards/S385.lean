import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2695 : block 2695 = true := by decide +kernel
private theorem block_2696 : block 2696 = true := by decide +kernel
private theorem block_2697 : block 2697 = true := by decide +kernel
private theorem block_2698 : block 2698 = true := by decide +kernel
private theorem block_2699 : block 2699 = true := by decide +kernel
private theorem block_2700 : block 2700 = true := by decide +kernel
private theorem block_2701 : block 2701 = true := by decide +kernel

theorem checked_S385 (b : ℕ) (hl : 2695 ≤ b) (hh : b < 2702) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2695 ∨ b = 2696 ∨ b = 2697 ∨ b = 2698 ∨ b = 2699 ∨ b = 2700 ∨ b = 2701 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2695
  · exact block_2696
  · exact block_2697
  · exact block_2698
  · exact block_2699
  · exact block_2700
  · exact block_2701

end BFAsymptotic.ExactNode.CachedNode15Sorted
