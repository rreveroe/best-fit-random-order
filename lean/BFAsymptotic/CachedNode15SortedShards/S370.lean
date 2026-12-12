import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2590 : block 2590 = true := by decide +kernel
private theorem block_2591 : block 2591 = true := by decide +kernel
private theorem block_2592 : block 2592 = true := by decide +kernel
private theorem block_2593 : block 2593 = true := by decide +kernel
private theorem block_2594 : block 2594 = true := by decide +kernel
private theorem block_2595 : block 2595 = true := by decide +kernel
private theorem block_2596 : block 2596 = true := by decide +kernel

theorem checked_S370 (b : ℕ) (hl : 2590 ≤ b) (hh : b < 2597) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2590 ∨ b = 2591 ∨ b = 2592 ∨ b = 2593 ∨ b = 2594 ∨ b = 2595 ∨ b = 2596 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2590
  · exact block_2591
  · exact block_2592
  · exact block_2593
  · exact block_2594
  · exact block_2595
  · exact block_2596

end BFAsymptotic.ExactNode.CachedNode15Sorted
