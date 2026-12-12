import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2982 : block 2982 = true := by decide +kernel
private theorem block_2983 : block 2983 = true := by decide +kernel
private theorem block_2984 : block 2984 = true := by decide +kernel
private theorem block_2985 : block 2985 = true := by decide +kernel
private theorem block_2986 : block 2986 = true := by decide +kernel
private theorem block_2987 : block 2987 = true := by decide +kernel
private theorem block_2988 : block 2988 = true := by decide +kernel

theorem checked_S426 (b : ℕ) (hl : 2982 ≤ b) (hh : b < 2989) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2982 ∨ b = 2983 ∨ b = 2984 ∨ b = 2985 ∨ b = 2986 ∨ b = 2987 ∨ b = 2988 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2982
  · exact block_2983
  · exact block_2984
  · exact block_2985
  · exact block_2986
  · exact block_2987
  · exact block_2988

end BFAsymptotic.ExactNode.CachedNode15Sorted
