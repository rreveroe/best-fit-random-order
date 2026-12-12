import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3437 : block 3437 = true := by decide +kernel
private theorem block_3438 : block 3438 = true := by decide +kernel
private theorem block_3439 : block 3439 = true := by decide +kernel
private theorem block_3440 : block 3440 = true := by decide +kernel
private theorem block_3441 : block 3441 = true := by decide +kernel
private theorem block_3442 : block 3442 = true := by decide +kernel
private theorem block_3443 : block 3443 = true := by decide +kernel

theorem checked_S491 (b : ℕ) (hl : 3437 ≤ b) (hh : b < 3444) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3437 ∨ b = 3438 ∨ b = 3439 ∨ b = 3440 ∨ b = 3441 ∨ b = 3442 ∨ b = 3443 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3437
  · exact block_3438
  · exact block_3439
  · exact block_3440
  · exact block_3441
  · exact block_3442
  · exact block_3443

end BFAsymptotic.ExactNode.CachedNode15Sorted
