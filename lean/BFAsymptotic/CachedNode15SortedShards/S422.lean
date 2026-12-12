import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2954 : block 2954 = true := by decide +kernel
private theorem block_2955 : block 2955 = true := by decide +kernel
private theorem block_2956 : block 2956 = true := by decide +kernel
private theorem block_2957 : block 2957 = true := by decide +kernel
private theorem block_2958 : block 2958 = true := by decide +kernel
private theorem block_2959 : block 2959 = true := by decide +kernel
private theorem block_2960 : block 2960 = true := by decide +kernel

theorem checked_S422 (b : ℕ) (hl : 2954 ≤ b) (hh : b < 2961) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2954 ∨ b = 2955 ∨ b = 2956 ∨ b = 2957 ∨ b = 2958 ∨ b = 2959 ∨ b = 2960 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2954
  · exact block_2955
  · exact block_2956
  · exact block_2957
  · exact block_2958
  · exact block_2959
  · exact block_2960

end BFAsymptotic.ExactNode.CachedNode15Sorted
