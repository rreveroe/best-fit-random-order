import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1638 : block 1638 = true := by decide +kernel
private theorem block_1639 : block 1639 = true := by decide +kernel
private theorem block_1640 : block 1640 = true := by decide +kernel
private theorem block_1641 : block 1641 = true := by decide +kernel
private theorem block_1642 : block 1642 = true := by decide +kernel
private theorem block_1643 : block 1643 = true := by decide +kernel
private theorem block_1644 : block 1644 = true := by decide +kernel
private theorem block_1645 : block 1645 = true := by decide +kernel
private theorem block_1646 : block 1646 = true := by decide +kernel
private theorem block_1647 : block 1647 = true := by decide +kernel
private theorem block_1648 : block 1648 = true := by decide +kernel
private theorem block_1649 : block 1649 = true := by decide +kernel
private theorem block_1650 : block 1650 = true := by decide +kernel
private theorem block_1651 : block 1651 = true := by decide +kernel

theorem checked_S117 (b : ℕ) (hl : 1638 ≤ b) (hh : b < 1652) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1638 ∨ b = 1639 ∨ b = 1640 ∨ b = 1641 ∨ b = 1642 ∨ b = 1643 ∨ b = 1644 ∨ b = 1645 ∨ b = 1646 ∨ b = 1647 ∨ b = 1648 ∨ b = 1649 ∨ b = 1650 ∨ b = 1651 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1638
  · exact block_1639
  · exact block_1640
  · exact block_1641
  · exact block_1642
  · exact block_1643
  · exact block_1644
  · exact block_1645
  · exact block_1646
  · exact block_1647
  · exact block_1648
  · exact block_1649
  · exact block_1650
  · exact block_1651

end BFAsymptotic.ExactNode.CachedNode22
