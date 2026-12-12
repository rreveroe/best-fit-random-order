import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2723 : block 2723 = true := by decide +kernel
private theorem block_2724 : block 2724 = true := by decide +kernel
private theorem block_2725 : block 2725 = true := by decide +kernel
private theorem block_2726 : block 2726 = true := by decide +kernel
private theorem block_2727 : block 2727 = true := by decide +kernel
private theorem block_2728 : block 2728 = true := by decide +kernel
private theorem block_2729 : block 2729 = true := by decide +kernel

theorem checked_S389 (b : ℕ) (hl : 2723 ≤ b) (hh : b < 2730) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2723 ∨ b = 2724 ∨ b = 2725 ∨ b = 2726 ∨ b = 2727 ∨ b = 2728 ∨ b = 2729 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2723
  · exact block_2724
  · exact block_2725
  · exact block_2726
  · exact block_2727
  · exact block_2728
  · exact block_2729

end BFAsymptotic.ExactNode.CachedNode15Sorted
