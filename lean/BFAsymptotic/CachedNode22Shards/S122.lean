import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1708 : block 1708 = true := by decide +kernel
private theorem block_1709 : block 1709 = true := by decide +kernel
private theorem block_1710 : block 1710 = true := by decide +kernel
private theorem block_1711 : block 1711 = true := by decide +kernel
private theorem block_1712 : block 1712 = true := by decide +kernel
private theorem block_1713 : block 1713 = true := by decide +kernel
private theorem block_1714 : block 1714 = true := by decide +kernel
private theorem block_1715 : block 1715 = true := by decide +kernel
private theorem block_1716 : block 1716 = true := by decide +kernel
private theorem block_1717 : block 1717 = true := by decide +kernel
private theorem block_1718 : block 1718 = true := by decide +kernel
private theorem block_1719 : block 1719 = true := by decide +kernel
private theorem block_1720 : block 1720 = true := by decide +kernel
private theorem block_1721 : block 1721 = true := by decide +kernel

theorem checked_S122 (b : ℕ) (hl : 1708 ≤ b) (hh : b < 1722) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1708 ∨ b = 1709 ∨ b = 1710 ∨ b = 1711 ∨ b = 1712 ∨ b = 1713 ∨ b = 1714 ∨ b = 1715 ∨ b = 1716 ∨ b = 1717 ∨ b = 1718 ∨ b = 1719 ∨ b = 1720 ∨ b = 1721 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1708
  · exact block_1709
  · exact block_1710
  · exact block_1711
  · exact block_1712
  · exact block_1713
  · exact block_1714
  · exact block_1715
  · exact block_1716
  · exact block_1717
  · exact block_1718
  · exact block_1719
  · exact block_1720
  · exact block_1721

end BFAsymptotic.ExactNode.CachedNode22
