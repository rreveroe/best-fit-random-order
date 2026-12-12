import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1631 : block 1631 = true := by decide +kernel
private theorem block_1632 : block 1632 = true := by decide +kernel
private theorem block_1633 : block 1633 = true := by decide +kernel
private theorem block_1634 : block 1634 = true := by decide +kernel
private theorem block_1635 : block 1635 = true := by decide +kernel
private theorem block_1636 : block 1636 = true := by decide +kernel
private theorem block_1637 : block 1637 = true := by decide +kernel

theorem checked_S233 (b : ℕ) (hl : 1631 ≤ b) (hh : b < 1638) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1631 ∨ b = 1632 ∨ b = 1633 ∨ b = 1634 ∨ b = 1635 ∨ b = 1636 ∨ b = 1637 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1631
  · exact block_1632
  · exact block_1633
  · exact block_1634
  · exact block_1635
  · exact block_1636
  · exact block_1637

end BFAsymptotic.ExactNode.CachedNode15Sorted
