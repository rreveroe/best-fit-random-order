import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1694 : block 1694 = true := by decide +kernel
private theorem block_1695 : block 1695 = true := by decide +kernel
private theorem block_1696 : block 1696 = true := by decide +kernel
private theorem block_1697 : block 1697 = true := by decide +kernel
private theorem block_1698 : block 1698 = true := by decide +kernel
private theorem block_1699 : block 1699 = true := by decide +kernel
private theorem block_1700 : block 1700 = true := by decide +kernel
private theorem block_1701 : block 1701 = true := by decide +kernel
private theorem block_1702 : block 1702 = true := by decide +kernel
private theorem block_1703 : block 1703 = true := by decide +kernel
private theorem block_1704 : block 1704 = true := by decide +kernel
private theorem block_1705 : block 1705 = true := by decide +kernel
private theorem block_1706 : block 1706 = true := by decide +kernel
private theorem block_1707 : block 1707 = true := by decide +kernel

theorem checked_S121 (b : ℕ) (hl : 1694 ≤ b) (hh : b < 1708) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1694 ∨ b = 1695 ∨ b = 1696 ∨ b = 1697 ∨ b = 1698 ∨ b = 1699 ∨ b = 1700 ∨ b = 1701 ∨ b = 1702 ∨ b = 1703 ∨ b = 1704 ∨ b = 1705 ∨ b = 1706 ∨ b = 1707 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1694
  · exact block_1695
  · exact block_1696
  · exact block_1697
  · exact block_1698
  · exact block_1699
  · exact block_1700
  · exact block_1701
  · exact block_1702
  · exact block_1703
  · exact block_1704
  · exact block_1705
  · exact block_1706
  · exact block_1707

end BFAsymptotic.ExactNode.CachedNode22
