import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3276 : block 3276 = true := by decide +kernel
private theorem block_3277 : block 3277 = true := by decide +kernel
private theorem block_3278 : block 3278 = true := by decide +kernel
private theorem block_3279 : block 3279 = true := by decide +kernel
private theorem block_3280 : block 3280 = true := by decide +kernel
private theorem block_3281 : block 3281 = true := by decide +kernel
private theorem block_3282 : block 3282 = true := by decide +kernel

theorem checked_S468 (b : ℕ) (hl : 3276 ≤ b) (hh : b < 3283) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3276 ∨ b = 3277 ∨ b = 3278 ∨ b = 3279 ∨ b = 3280 ∨ b = 3281 ∨ b = 3282 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3276
  · exact block_3277
  · exact block_3278
  · exact block_3279
  · exact block_3280
  · exact block_3281
  · exact block_3282

end BFAsymptotic.ExactNode.CachedNode15Sorted
