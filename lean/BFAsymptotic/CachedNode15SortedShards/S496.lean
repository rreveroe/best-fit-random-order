import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3472 : block 3472 = true := by decide +kernel
private theorem block_3473 : block 3473 = true := by decide +kernel
private theorem block_3474 : block 3474 = true := by decide +kernel
private theorem block_3475 : block 3475 = true := by decide +kernel
private theorem block_3476 : block 3476 = true := by decide +kernel
private theorem block_3477 : block 3477 = true := by decide +kernel
private theorem block_3478 : block 3478 = true := by decide +kernel

theorem checked_S496 (b : ℕ) (hl : 3472 ≤ b) (hh : b < 3479) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3472 ∨ b = 3473 ∨ b = 3474 ∨ b = 3475 ∨ b = 3476 ∨ b = 3477 ∨ b = 3478 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3472
  · exact block_3473
  · exact block_3474
  · exact block_3475
  · exact block_3476
  · exact block_3477
  · exact block_3478

end BFAsymptotic.ExactNode.CachedNode15Sorted
