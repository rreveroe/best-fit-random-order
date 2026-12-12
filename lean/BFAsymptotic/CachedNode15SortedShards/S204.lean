import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1428 : block 1428 = true := by decide +kernel
private theorem block_1429 : block 1429 = true := by decide +kernel
private theorem block_1430 : block 1430 = true := by decide +kernel
private theorem block_1431 : block 1431 = true := by decide +kernel
private theorem block_1432 : block 1432 = true := by decide +kernel
private theorem block_1433 : block 1433 = true := by decide +kernel
private theorem block_1434 : block 1434 = true := by decide +kernel

theorem checked_S204 (b : ℕ) (hl : 1428 ≤ b) (hh : b < 1435) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1428 ∨ b = 1429 ∨ b = 1430 ∨ b = 1431 ∨ b = 1432 ∨ b = 1433 ∨ b = 1434 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1428
  · exact block_1429
  · exact block_1430
  · exact block_1431
  · exact block_1432
  · exact block_1433
  · exact block_1434

end BFAsymptotic.ExactNode.CachedNode15Sorted
