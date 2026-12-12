import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3360 : block 3360 = true := by decide +kernel
private theorem block_3361 : block 3361 = true := by decide +kernel
private theorem block_3362 : block 3362 = true := by decide +kernel
private theorem block_3363 : block 3363 = true := by decide +kernel
private theorem block_3364 : block 3364 = true := by decide +kernel
private theorem block_3365 : block 3365 = true := by decide +kernel
private theorem block_3366 : block 3366 = true := by decide +kernel

theorem checked_S480 (b : ℕ) (hl : 3360 ≤ b) (hh : b < 3367) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3360 ∨ b = 3361 ∨ b = 3362 ∨ b = 3363 ∨ b = 3364 ∨ b = 3365 ∨ b = 3366 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3360
  · exact block_3361
  · exact block_3362
  · exact block_3363
  · exact block_3364
  · exact block_3365
  · exact block_3366

end BFAsymptotic.ExactNode.CachedNode15Sorted
