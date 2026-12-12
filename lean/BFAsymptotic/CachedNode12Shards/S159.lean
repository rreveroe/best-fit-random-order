import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1590 : block 1590 = true := by decide +kernel
private theorem block_1591 : block 1591 = true := by decide +kernel
private theorem block_1592 : block 1592 = true := by decide +kernel
private theorem block_1593 : block 1593 = true := by decide +kernel
private theorem block_1594 : block 1594 = true := by decide +kernel
private theorem block_1595 : block 1595 = true := by decide +kernel
private theorem block_1596 : block 1596 = true := by decide +kernel
private theorem block_1597 : block 1597 = true := by decide +kernel
private theorem block_1598 : block 1598 = true := by decide +kernel
private theorem block_1599 : block 1599 = true := by decide +kernel

theorem checked_S159 (b : ℕ) (hl : 1590 ≤ b) (hh : b < 1600) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1590 ∨ b = 1591 ∨ b = 1592 ∨ b = 1593 ∨ b = 1594 ∨ b = 1595 ∨ b = 1596 ∨ b = 1597 ∨ b = 1598 ∨ b = 1599 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1590
  · exact block_1591
  · exact block_1592
  · exact block_1593
  · exact block_1594
  · exact block_1595
  · exact block_1596
  · exact block_1597
  · exact block_1598
  · exact block_1599

end BFAsymptotic.ExactNode.CachedNode12
