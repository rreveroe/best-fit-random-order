import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1680 : block 1680 = true := by decide +kernel
private theorem block_1681 : block 1681 = true := by decide +kernel
private theorem block_1682 : block 1682 = true := by decide +kernel
private theorem block_1683 : block 1683 = true := by decide +kernel
private theorem block_1684 : block 1684 = true := by decide +kernel
private theorem block_1685 : block 1685 = true := by decide +kernel
private theorem block_1686 : block 1686 = true := by decide +kernel
private theorem block_1687 : block 1687 = true := by decide +kernel
private theorem block_1688 : block 1688 = true := by decide +kernel
private theorem block_1689 : block 1689 = true := by decide +kernel
private theorem block_1690 : block 1690 = true := by decide +kernel
private theorem block_1691 : block 1691 = true := by decide +kernel
private theorem block_1692 : block 1692 = true := by decide +kernel
private theorem block_1693 : block 1693 = true := by decide +kernel

theorem checked_S120 (b : ℕ) (hl : 1680 ≤ b) (hh : b < 1694) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1680 ∨ b = 1681 ∨ b = 1682 ∨ b = 1683 ∨ b = 1684 ∨ b = 1685 ∨ b = 1686 ∨ b = 1687 ∨ b = 1688 ∨ b = 1689 ∨ b = 1690 ∨ b = 1691 ∨ b = 1692 ∨ b = 1693 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1680
  · exact block_1681
  · exact block_1682
  · exact block_1683
  · exact block_1684
  · exact block_1685
  · exact block_1686
  · exact block_1687
  · exact block_1688
  · exact block_1689
  · exact block_1690
  · exact block_1691
  · exact block_1692
  · exact block_1693

end BFAsymptotic.ExactNode.CachedNode22
