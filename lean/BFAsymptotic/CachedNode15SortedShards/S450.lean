import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3150 : block 3150 = true := by decide +kernel
private theorem block_3151 : block 3151 = true := by decide +kernel
private theorem block_3152 : block 3152 = true := by decide +kernel
private theorem block_3153 : block 3153 = true := by decide +kernel
private theorem block_3154 : block 3154 = true := by decide +kernel
private theorem block_3155 : block 3155 = true := by decide +kernel
private theorem block_3156 : block 3156 = true := by decide +kernel

theorem checked_S450 (b : ℕ) (hl : 3150 ≤ b) (hh : b < 3157) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3150 ∨ b = 3151 ∨ b = 3152 ∨ b = 3153 ∨ b = 3154 ∨ b = 3155 ∨ b = 3156 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3150
  · exact block_3151
  · exact block_3152
  · exact block_3153
  · exact block_3154
  · exact block_3155
  · exact block_3156

end BFAsymptotic.ExactNode.CachedNode15Sorted
