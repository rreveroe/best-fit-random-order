import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2674 : block 2674 = true := by decide +kernel
private theorem block_2675 : block 2675 = true := by decide +kernel
private theorem block_2676 : block 2676 = true := by decide +kernel
private theorem block_2677 : block 2677 = true := by decide +kernel
private theorem block_2678 : block 2678 = true := by decide +kernel
private theorem block_2679 : block 2679 = true := by decide +kernel
private theorem block_2680 : block 2680 = true := by decide +kernel

theorem checked_S382 (b : ℕ) (hl : 2674 ≤ b) (hh : b < 2681) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2674 ∨ b = 2675 ∨ b = 2676 ∨ b = 2677 ∨ b = 2678 ∨ b = 2679 ∨ b = 2680 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2674
  · exact block_2675
  · exact block_2676
  · exact block_2677
  · exact block_2678
  · exact block_2679
  · exact block_2680

end BFAsymptotic.ExactNode.CachedNode15Sorted
