import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3409 : block 3409 = true := by decide +kernel
private theorem block_3410 : block 3410 = true := by decide +kernel
private theorem block_3411 : block 3411 = true := by decide +kernel
private theorem block_3412 : block 3412 = true := by decide +kernel
private theorem block_3413 : block 3413 = true := by decide +kernel
private theorem block_3414 : block 3414 = true := by decide +kernel
private theorem block_3415 : block 3415 = true := by decide +kernel

theorem checked_S487 (b : ℕ) (hl : 3409 ≤ b) (hh : b < 3416) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3409 ∨ b = 3410 ∨ b = 3411 ∨ b = 3412 ∨ b = 3413 ∨ b = 3414 ∨ b = 3415 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3409
  · exact block_3410
  · exact block_3411
  · exact block_3412
  · exact block_3413
  · exact block_3414
  · exact block_3415

end BFAsymptotic.ExactNode.CachedNode15Sorted
