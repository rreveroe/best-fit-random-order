import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1484 : block 1484 = true := by decide +kernel
private theorem block_1485 : block 1485 = true := by decide +kernel
private theorem block_1486 : block 1486 = true := by decide +kernel
private theorem block_1487 : block 1487 = true := by decide +kernel
private theorem block_1488 : block 1488 = true := by decide +kernel
private theorem block_1489 : block 1489 = true := by decide +kernel
private theorem block_1490 : block 1490 = true := by decide +kernel

theorem checked_S212 (b : ℕ) (hl : 1484 ≤ b) (hh : b < 1491) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1484 ∨ b = 1485 ∨ b = 1486 ∨ b = 1487 ∨ b = 1488 ∨ b = 1489 ∨ b = 1490 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1484
  · exact block_1485
  · exact block_1486
  · exact block_1487
  · exact block_1488
  · exact block_1489
  · exact block_1490

end BFAsymptotic.ExactNode.CachedNode15Sorted
