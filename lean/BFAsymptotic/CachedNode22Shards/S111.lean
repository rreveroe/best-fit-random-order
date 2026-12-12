import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1554 : block 1554 = true := by decide +kernel
private theorem block_1555 : block 1555 = true := by decide +kernel
private theorem block_1556 : block 1556 = true := by decide +kernel
private theorem block_1557 : block 1557 = true := by decide +kernel
private theorem block_1558 : block 1558 = true := by decide +kernel
private theorem block_1559 : block 1559 = true := by decide +kernel
private theorem block_1560 : block 1560 = true := by decide +kernel
private theorem block_1561 : block 1561 = true := by decide +kernel
private theorem block_1562 : block 1562 = true := by decide +kernel
private theorem block_1563 : block 1563 = true := by decide +kernel
private theorem block_1564 : block 1564 = true := by decide +kernel
private theorem block_1565 : block 1565 = true := by decide +kernel
private theorem block_1566 : block 1566 = true := by decide +kernel
private theorem block_1567 : block 1567 = true := by decide +kernel

theorem checked_S111 (b : ℕ) (hl : 1554 ≤ b) (hh : b < 1568) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1554 ∨ b = 1555 ∨ b = 1556 ∨ b = 1557 ∨ b = 1558 ∨ b = 1559 ∨ b = 1560 ∨ b = 1561 ∨ b = 1562 ∨ b = 1563 ∨ b = 1564 ∨ b = 1565 ∨ b = 1566 ∨ b = 1567 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1554
  · exact block_1555
  · exact block_1556
  · exact block_1557
  · exact block_1558
  · exact block_1559
  · exact block_1560
  · exact block_1561
  · exact block_1562
  · exact block_1563
  · exact block_1564
  · exact block_1565
  · exact block_1566
  · exact block_1567

end BFAsymptotic.ExactNode.CachedNode22
