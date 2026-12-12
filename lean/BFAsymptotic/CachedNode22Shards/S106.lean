import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_1491 : block 1491 = true := by decide +kernel
private theorem block_1492 : block 1492 = true := by decide +kernel
private theorem block_1493 : block 1493 = true := by decide +kernel
private theorem block_1494 : block 1494 = true := by decide +kernel
private theorem block_1495 : block 1495 = true := by decide +kernel
private theorem block_1496 : block 1496 = true := by decide +kernel
private theorem block_1497 : block 1497 = true := by decide +kernel

theorem checked_S106 (b : ℕ) (hl : 1484 ≤ b) (hh : b < 1498) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1484 ∨ b = 1485 ∨ b = 1486 ∨ b = 1487 ∨ b = 1488 ∨ b = 1489 ∨ b = 1490 ∨ b = 1491 ∨ b = 1492 ∨ b = 1493 ∨ b = 1494 ∨ b = 1495 ∨ b = 1496 ∨ b = 1497 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1484
  · exact block_1485
  · exact block_1486
  · exact block_1487
  · exact block_1488
  · exact block_1489
  · exact block_1490
  · exact block_1491
  · exact block_1492
  · exact block_1493
  · exact block_1494
  · exact block_1495
  · exact block_1496
  · exact block_1497

end BFAsymptotic.ExactNode.CachedNode22
