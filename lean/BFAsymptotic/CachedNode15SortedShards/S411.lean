import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2877 : block 2877 = true := by decide +kernel
private theorem block_2878 : block 2878 = true := by decide +kernel
private theorem block_2879 : block 2879 = true := by decide +kernel
private theorem block_2880 : block 2880 = true := by decide +kernel
private theorem block_2881 : block 2881 = true := by decide +kernel
private theorem block_2882 : block 2882 = true := by decide +kernel
private theorem block_2883 : block 2883 = true := by decide +kernel

theorem checked_S411 (b : ℕ) (hl : 2877 ≤ b) (hh : b < 2884) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2877 ∨ b = 2878 ∨ b = 2879 ∨ b = 2880 ∨ b = 2881 ∨ b = 2882 ∨ b = 2883 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2877
  · exact block_2878
  · exact block_2879
  · exact block_2880
  · exact block_2881
  · exact block_2882
  · exact block_2883

end BFAsymptotic.ExactNode.CachedNode15Sorted
