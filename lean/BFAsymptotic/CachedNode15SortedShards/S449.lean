import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3143 : block 3143 = true := by decide +kernel
private theorem block_3144 : block 3144 = true := by decide +kernel
private theorem block_3145 : block 3145 = true := by decide +kernel
private theorem block_3146 : block 3146 = true := by decide +kernel
private theorem block_3147 : block 3147 = true := by decide +kernel
private theorem block_3148 : block 3148 = true := by decide +kernel
private theorem block_3149 : block 3149 = true := by decide +kernel

theorem checked_S449 (b : ℕ) (hl : 3143 ≤ b) (hh : b < 3150) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3143 ∨ b = 3144 ∨ b = 3145 ∨ b = 3146 ∨ b = 3147 ∨ b = 3148 ∨ b = 3149 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3143
  · exact block_3144
  · exact block_3145
  · exact block_3146
  · exact block_3147
  · exact block_3148
  · exact block_3149

end BFAsymptotic.ExactNode.CachedNode15Sorted
