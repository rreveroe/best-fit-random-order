import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2905 : block 2905 = true := by decide +kernel
private theorem block_2906 : block 2906 = true := by decide +kernel
private theorem block_2907 : block 2907 = true := by decide +kernel
private theorem block_2908 : block 2908 = true := by decide +kernel
private theorem block_2909 : block 2909 = true := by decide +kernel
private theorem block_2910 : block 2910 = true := by decide +kernel
private theorem block_2911 : block 2911 = true := by decide +kernel

theorem checked_S415 (b : ℕ) (hl : 2905 ≤ b) (hh : b < 2912) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2905 ∨ b = 2906 ∨ b = 2907 ∨ b = 2908 ∨ b = 2909 ∨ b = 2910 ∨ b = 2911 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2905
  · exact block_2906
  · exact block_2907
  · exact block_2908
  · exact block_2909
  · exact block_2910
  · exact block_2911

end BFAsymptotic.ExactNode.CachedNode15Sorted
