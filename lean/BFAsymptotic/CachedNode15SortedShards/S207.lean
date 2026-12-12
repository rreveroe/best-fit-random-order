import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1449 : block 1449 = true := by decide +kernel
private theorem block_1450 : block 1450 = true := by decide +kernel
private theorem block_1451 : block 1451 = true := by decide +kernel
private theorem block_1452 : block 1452 = true := by decide +kernel
private theorem block_1453 : block 1453 = true := by decide +kernel
private theorem block_1454 : block 1454 = true := by decide +kernel
private theorem block_1455 : block 1455 = true := by decide +kernel

theorem checked_S207 (b : ℕ) (hl : 1449 ≤ b) (hh : b < 1456) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1449 ∨ b = 1450 ∨ b = 1451 ∨ b = 1452 ∨ b = 1453 ∨ b = 1454 ∨ b = 1455 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1449
  · exact block_1450
  · exact block_1451
  · exact block_1452
  · exact block_1453
  · exact block_1454
  · exact block_1455

end BFAsymptotic.ExactNode.CachedNode15Sorted
