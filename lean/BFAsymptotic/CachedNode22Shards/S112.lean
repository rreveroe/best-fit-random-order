import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1568 : block 1568 = true := by decide +kernel
private theorem block_1569 : block 1569 = true := by decide +kernel
private theorem block_1570 : block 1570 = true := by decide +kernel
private theorem block_1571 : block 1571 = true := by decide +kernel
private theorem block_1572 : block 1572 = true := by decide +kernel
private theorem block_1573 : block 1573 = true := by decide +kernel
private theorem block_1574 : block 1574 = true := by decide +kernel
private theorem block_1575 : block 1575 = true := by decide +kernel
private theorem block_1576 : block 1576 = true := by decide +kernel
private theorem block_1577 : block 1577 = true := by decide +kernel
private theorem block_1578 : block 1578 = true := by decide +kernel
private theorem block_1579 : block 1579 = true := by decide +kernel
private theorem block_1580 : block 1580 = true := by decide +kernel
private theorem block_1581 : block 1581 = true := by decide +kernel

theorem checked_S112 (b : ℕ) (hl : 1568 ≤ b) (hh : b < 1582) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1568 ∨ b = 1569 ∨ b = 1570 ∨ b = 1571 ∨ b = 1572 ∨ b = 1573 ∨ b = 1574 ∨ b = 1575 ∨ b = 1576 ∨ b = 1577 ∨ b = 1578 ∨ b = 1579 ∨ b = 1580 ∨ b = 1581 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1568
  · exact block_1569
  · exact block_1570
  · exact block_1571
  · exact block_1572
  · exact block_1573
  · exact block_1574
  · exact block_1575
  · exact block_1576
  · exact block_1577
  · exact block_1578
  · exact block_1579
  · exact block_1580
  · exact block_1581

end BFAsymptotic.ExactNode.CachedNode22
