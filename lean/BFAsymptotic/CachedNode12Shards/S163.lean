import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1630 : block 1630 = true := by decide +kernel
private theorem block_1631 : block 1631 = true := by decide +kernel
private theorem block_1632 : block 1632 = true := by decide +kernel
private theorem block_1633 : block 1633 = true := by decide +kernel
private theorem block_1634 : block 1634 = true := by decide +kernel
private theorem block_1635 : block 1635 = true := by decide +kernel
private theorem block_1636 : block 1636 = true := by decide +kernel
private theorem block_1637 : block 1637 = true := by decide +kernel
private theorem block_1638 : block 1638 = true := by decide +kernel
private theorem block_1639 : block 1639 = true := by decide +kernel

theorem checked_S163 (b : ℕ) (hl : 1630 ≤ b) (hh : b < 1640) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1630 ∨ b = 1631 ∨ b = 1632 ∨ b = 1633 ∨ b = 1634 ∨ b = 1635 ∨ b = 1636 ∨ b = 1637 ∨ b = 1638 ∨ b = 1639 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1630
  · exact block_1631
  · exact block_1632
  · exact block_1633
  · exact block_1634
  · exact block_1635
  · exact block_1636
  · exact block_1637
  · exact block_1638
  · exact block_1639

end BFAsymptotic.ExactNode.CachedNode12
