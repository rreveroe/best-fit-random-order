import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1480 : block 1480 = true := by decide +kernel
private theorem block_1481 : block 1481 = true := by decide +kernel
private theorem block_1482 : block 1482 = true := by decide +kernel
private theorem block_1483 : block 1483 = true := by decide +kernel
private theorem block_1484 : block 1484 = true := by decide +kernel
private theorem block_1485 : block 1485 = true := by decide +kernel
private theorem block_1486 : block 1486 = true := by decide +kernel
private theorem block_1487 : block 1487 = true := by decide +kernel
private theorem block_1488 : block 1488 = true := by decide +kernel
private theorem block_1489 : block 1489 = true := by decide +kernel

theorem checked_S148 (b : ℕ) (hl : 1480 ≤ b) (hh : b < 1490) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1480 ∨ b = 1481 ∨ b = 1482 ∨ b = 1483 ∨ b = 1484 ∨ b = 1485 ∨ b = 1486 ∨ b = 1487 ∨ b = 1488 ∨ b = 1489 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1480
  · exact block_1481
  · exact block_1482
  · exact block_1483
  · exact block_1484
  · exact block_1485
  · exact block_1486
  · exact block_1487
  · exact block_1488
  · exact block_1489

end BFAsymptotic.ExactNode.CachedNode12
