import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3192 : block 3192 = true := by decide +kernel
private theorem block_3193 : block 3193 = true := by decide +kernel
private theorem block_3194 : block 3194 = true := by decide +kernel
private theorem block_3195 : block 3195 = true := by decide +kernel
private theorem block_3196 : block 3196 = true := by decide +kernel
private theorem block_3197 : block 3197 = true := by decide +kernel
private theorem block_3198 : block 3198 = true := by decide +kernel

theorem checked_S456 (b : ℕ) (hl : 3192 ≤ b) (hh : b < 3199) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3192 ∨ b = 3193 ∨ b = 3194 ∨ b = 3195 ∨ b = 3196 ∨ b = 3197 ∨ b = 3198 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3192
  · exact block_3193
  · exact block_3194
  · exact block_3195
  · exact block_3196
  · exact block_3197
  · exact block_3198

end BFAsymptotic.ExactNode.CachedNode15Sorted
