import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1652 : block 1652 = true := by decide +kernel
private theorem block_1653 : block 1653 = true := by decide +kernel
private theorem block_1654 : block 1654 = true := by decide +kernel
private theorem block_1655 : block 1655 = true := by decide +kernel
private theorem block_1656 : block 1656 = true := by decide +kernel
private theorem block_1657 : block 1657 = true := by decide +kernel
private theorem block_1658 : block 1658 = true := by decide +kernel
private theorem block_1659 : block 1659 = true := by decide +kernel
private theorem block_1660 : block 1660 = true := by decide +kernel
private theorem block_1661 : block 1661 = true := by decide +kernel
private theorem block_1662 : block 1662 = true := by decide +kernel
private theorem block_1663 : block 1663 = true := by decide +kernel
private theorem block_1664 : block 1664 = true := by decide +kernel
private theorem block_1665 : block 1665 = true := by decide +kernel

theorem checked_S118 (b : ℕ) (hl : 1652 ≤ b) (hh : b < 1666) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1652 ∨ b = 1653 ∨ b = 1654 ∨ b = 1655 ∨ b = 1656 ∨ b = 1657 ∨ b = 1658 ∨ b = 1659 ∨ b = 1660 ∨ b = 1661 ∨ b = 1662 ∨ b = 1663 ∨ b = 1664 ∨ b = 1665 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1652
  · exact block_1653
  · exact block_1654
  · exact block_1655
  · exact block_1656
  · exact block_1657
  · exact block_1658
  · exact block_1659
  · exact block_1660
  · exact block_1661
  · exact block_1662
  · exact block_1663
  · exact block_1664
  · exact block_1665

end BFAsymptotic.ExactNode.CachedNode22
