import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2863 : block 2863 = true := by decide +kernel
private theorem block_2864 : block 2864 = true := by decide +kernel
private theorem block_2865 : block 2865 = true := by decide +kernel
private theorem block_2866 : block 2866 = true := by decide +kernel
private theorem block_2867 : block 2867 = true := by decide +kernel
private theorem block_2868 : block 2868 = true := by decide +kernel
private theorem block_2869 : block 2869 = true := by decide +kernel

theorem checked_S409 (b : ℕ) (hl : 2863 ≤ b) (hh : b < 2870) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2863 ∨ b = 2864 ∨ b = 2865 ∨ b = 2866 ∨ b = 2867 ∨ b = 2868 ∨ b = 2869 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2863
  · exact block_2864
  · exact block_2865
  · exact block_2866
  · exact block_2867
  · exact block_2868
  · exact block_2869

end BFAsymptotic.ExactNode.CachedNode15Sorted
