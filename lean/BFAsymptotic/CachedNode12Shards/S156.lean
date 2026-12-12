import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1560 : block 1560 = true := by decide +kernel
private theorem block_1561 : block 1561 = true := by decide +kernel
private theorem block_1562 : block 1562 = true := by decide +kernel
private theorem block_1563 : block 1563 = true := by decide +kernel
private theorem block_1564 : block 1564 = true := by decide +kernel
private theorem block_1565 : block 1565 = true := by decide +kernel
private theorem block_1566 : block 1566 = true := by decide +kernel
private theorem block_1567 : block 1567 = true := by decide +kernel
private theorem block_1568 : block 1568 = true := by decide +kernel
private theorem block_1569 : block 1569 = true := by decide +kernel

theorem checked_S156 (b : ℕ) (hl : 1560 ≤ b) (hh : b < 1570) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1560 ∨ b = 1561 ∨ b = 1562 ∨ b = 1563 ∨ b = 1564 ∨ b = 1565 ∨ b = 1566 ∨ b = 1567 ∨ b = 1568 ∨ b = 1569 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1560
  · exact block_1561
  · exact block_1562
  · exact block_1563
  · exact block_1564
  · exact block_1565
  · exact block_1566
  · exact block_1567
  · exact block_1568
  · exact block_1569

end BFAsymptotic.ExactNode.CachedNode12
