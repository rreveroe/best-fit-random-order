import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3456 : block 3456 = true := by decide +kernel
private theorem block_3457 : block 3457 = true := by decide +kernel
private theorem block_3458 : block 3458 = true := by decide +kernel
private theorem block_3459 : block 3459 = true := by decide +kernel
private theorem block_3460 : block 3460 = true := by decide +kernel
private theorem block_3461 : block 3461 = true := by decide +kernel
private theorem block_3462 : block 3462 = true := by decide +kernel
private theorem block_3463 : block 3463 = true := by decide +kernel
private theorem block_3464 : block 3464 = true := by decide +kernel

theorem checked_S384 (b : ℕ) (hl : 3456 ≤ b) (hh : b < 3465) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3456 ∨ b = 3457 ∨ b = 3458 ∨ b = 3459 ∨ b = 3460 ∨ b = 3461 ∨ b = 3462 ∨ b = 3463 ∨ b = 3464 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3456
  · exact block_3457
  · exact block_3458
  · exact block_3459
  · exact block_3460
  · exact block_3461
  · exact block_3462
  · exact block_3463
  · exact block_3464

end BFAsymptotic.ExactNode.CachedNode16
