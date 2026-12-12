import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2751 : block 2751 = true := by decide +kernel
private theorem block_2752 : block 2752 = true := by decide +kernel
private theorem block_2753 : block 2753 = true := by decide +kernel
private theorem block_2754 : block 2754 = true := by decide +kernel
private theorem block_2755 : block 2755 = true := by decide +kernel
private theorem block_2756 : block 2756 = true := by decide +kernel
private theorem block_2757 : block 2757 = true := by decide +kernel

theorem checked_S393 (b : ℕ) (hl : 2751 ≤ b) (hh : b < 2758) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2751 ∨ b = 2752 ∨ b = 2753 ∨ b = 2754 ∨ b = 2755 ∨ b = 2756 ∨ b = 2757 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2751
  · exact block_2752
  · exact block_2753
  · exact block_2754
  · exact block_2755
  · exact block_2756
  · exact block_2757

end BFAsymptotic.ExactNode.CachedNode15Sorted
