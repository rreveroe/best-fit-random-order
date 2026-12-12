import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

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

theorem checked_S157 (b : ℕ) (hl : 1570 ≤ b) (hh : b < 1580) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1570 ∨ b = 1571 ∨ b = 1572 ∨ b = 1573 ∨ b = 1574 ∨ b = 1575 ∨ b = 1576 ∨ b = 1577 ∨ b = 1578 ∨ b = 1579 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end BFAsymptotic.ExactNode.CachedNode12
