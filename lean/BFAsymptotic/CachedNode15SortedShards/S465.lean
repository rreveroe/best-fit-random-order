import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3255 : block 3255 = true := by decide +kernel
private theorem block_3256 : block 3256 = true := by decide +kernel
private theorem block_3257 : block 3257 = true := by decide +kernel
private theorem block_3258 : block 3258 = true := by decide +kernel
private theorem block_3259 : block 3259 = true := by decide +kernel
private theorem block_3260 : block 3260 = true := by decide +kernel
private theorem block_3261 : block 3261 = true := by decide +kernel

theorem checked_S465 (b : ℕ) (hl : 3255 ≤ b) (hh : b < 3262) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3255 ∨ b = 3256 ∨ b = 3257 ∨ b = 3258 ∨ b = 3259 ∨ b = 3260 ∨ b = 3261 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3255
  · exact block_3256
  · exact block_3257
  · exact block_3258
  · exact block_3259
  · exact block_3260
  · exact block_3261

end BFAsymptotic.ExactNode.CachedNode15Sorted
