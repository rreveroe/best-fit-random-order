import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1666 : block 1666 = true := by decide +kernel
private theorem block_1667 : block 1667 = true := by decide +kernel
private theorem block_1668 : block 1668 = true := by decide +kernel
private theorem block_1669 : block 1669 = true := by decide +kernel
private theorem block_1670 : block 1670 = true := by decide +kernel
private theorem block_1671 : block 1671 = true := by decide +kernel
private theorem block_1672 : block 1672 = true := by decide +kernel
private theorem block_1673 : block 1673 = true := by decide +kernel
private theorem block_1674 : block 1674 = true := by decide +kernel
private theorem block_1675 : block 1675 = true := by decide +kernel
private theorem block_1676 : block 1676 = true := by decide +kernel
private theorem block_1677 : block 1677 = true := by decide +kernel
private theorem block_1678 : block 1678 = true := by decide +kernel
private theorem block_1679 : block 1679 = true := by decide +kernel

theorem checked_S119 (b : ℕ) (hl : 1666 ≤ b) (hh : b < 1680) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1666 ∨ b = 1667 ∨ b = 1668 ∨ b = 1669 ∨ b = 1670 ∨ b = 1671 ∨ b = 1672 ∨ b = 1673 ∨ b = 1674 ∨ b = 1675 ∨ b = 1676 ∨ b = 1677 ∨ b = 1678 ∨ b = 1679 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1666
  · exact block_1667
  · exact block_1668
  · exact block_1669
  · exact block_1670
  · exact block_1671
  · exact block_1672
  · exact block_1673
  · exact block_1674
  · exact block_1675
  · exact block_1676
  · exact block_1677
  · exact block_1678
  · exact block_1679

end BFAsymptotic.ExactNode.CachedNode22
