import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3073 : block 3073 = true := by decide +kernel
private theorem block_3074 : block 3074 = true := by decide +kernel
private theorem block_3075 : block 3075 = true := by decide +kernel
private theorem block_3076 : block 3076 = true := by decide +kernel
private theorem block_3077 : block 3077 = true := by decide +kernel
private theorem block_3078 : block 3078 = true := by decide +kernel
private theorem block_3079 : block 3079 = true := by decide +kernel

theorem checked_S439 (b : ℕ) (hl : 3073 ≤ b) (hh : b < 3080) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3073 ∨ b = 3074 ∨ b = 3075 ∨ b = 3076 ∨ b = 3077 ∨ b = 3078 ∨ b = 3079 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3073
  · exact block_3074
  · exact block_3075
  · exact block_3076
  · exact block_3077
  · exact block_3078
  · exact block_3079

end BFAsymptotic.ExactNode.CachedNode15Sorted
