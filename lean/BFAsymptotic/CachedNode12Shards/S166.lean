import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1660 : block 1660 = true := by decide +kernel
private theorem block_1661 : block 1661 = true := by decide +kernel
private theorem block_1662 : block 1662 = true := by decide +kernel
private theorem block_1663 : block 1663 = true := by decide +kernel
private theorem block_1664 : block 1664 = true := by decide +kernel
private theorem block_1665 : block 1665 = true := by decide +kernel
private theorem block_1666 : block 1666 = true := by decide +kernel
private theorem block_1667 : block 1667 = true := by decide +kernel
private theorem block_1668 : block 1668 = true := by decide +kernel
private theorem block_1669 : block 1669 = true := by decide +kernel

theorem checked_S166 (b : ℕ) (hl : 1660 ≤ b) (hh : b < 1670) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1660 ∨ b = 1661 ∨ b = 1662 ∨ b = 1663 ∨ b = 1664 ∨ b = 1665 ∨ b = 1666 ∨ b = 1667 ∨ b = 1668 ∨ b = 1669 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1660
  · exact block_1661
  · exact block_1662
  · exact block_1663
  · exact block_1664
  · exact block_1665
  · exact block_1666
  · exact block_1667
  · exact block_1668
  · exact block_1669

end BFAsymptotic.ExactNode.CachedNode12
