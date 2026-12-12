import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1687 : block 1687 = true := by decide +kernel
private theorem block_1688 : block 1688 = true := by decide +kernel
private theorem block_1689 : block 1689 = true := by decide +kernel
private theorem block_1690 : block 1690 = true := by decide +kernel
private theorem block_1691 : block 1691 = true := by decide +kernel
private theorem block_1692 : block 1692 = true := by decide +kernel
private theorem block_1693 : block 1693 = true := by decide +kernel

theorem checked_S241 (b : ℕ) (hl : 1687 ≤ b) (hh : b < 1694) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1687 ∨ b = 1688 ∨ b = 1689 ∨ b = 1690 ∨ b = 1691 ∨ b = 1692 ∨ b = 1693 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1687
  · exact block_1688
  · exact block_1689
  · exact block_1690
  · exact block_1691
  · exact block_1692
  · exact block_1693

end BFAsymptotic.ExactNode.CachedNode15Sorted
