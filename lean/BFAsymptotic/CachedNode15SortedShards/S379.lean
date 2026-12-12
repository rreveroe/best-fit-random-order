import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2653 : block 2653 = true := by decide +kernel
private theorem block_2654 : block 2654 = true := by decide +kernel
private theorem block_2655 : block 2655 = true := by decide +kernel
private theorem block_2656 : block 2656 = true := by decide +kernel
private theorem block_2657 : block 2657 = true := by decide +kernel
private theorem block_2658 : block 2658 = true := by decide +kernel
private theorem block_2659 : block 2659 = true := by decide +kernel

theorem checked_S379 (b : ℕ) (hl : 2653 ≤ b) (hh : b < 2660) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2653 ∨ b = 2654 ∨ b = 2655 ∨ b = 2656 ∨ b = 2657 ∨ b = 2658 ∨ b = 2659 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2653
  · exact block_2654
  · exact block_2655
  · exact block_2656
  · exact block_2657
  · exact block_2658
  · exact block_2659

end BFAsymptotic.ExactNode.CachedNode15Sorted
