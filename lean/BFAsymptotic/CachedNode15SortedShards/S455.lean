import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3185 : block 3185 = true := by decide +kernel
private theorem block_3186 : block 3186 = true := by decide +kernel
private theorem block_3187 : block 3187 = true := by decide +kernel
private theorem block_3188 : block 3188 = true := by decide +kernel
private theorem block_3189 : block 3189 = true := by decide +kernel
private theorem block_3190 : block 3190 = true := by decide +kernel
private theorem block_3191 : block 3191 = true := by decide +kernel

theorem checked_S455 (b : ℕ) (hl : 3185 ≤ b) (hh : b < 3192) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3185 ∨ b = 3186 ∨ b = 3187 ∨ b = 3188 ∨ b = 3189 ∨ b = 3190 ∨ b = 3191 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3185
  · exact block_3186
  · exact block_3187
  · exact block_3188
  · exact block_3189
  · exact block_3190
  · exact block_3191

end BFAsymptotic.ExactNode.CachedNode15Sorted
