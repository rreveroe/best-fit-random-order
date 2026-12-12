import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1692 : block 1692 = true := by decide +kernel
private theorem block_1693 : block 1693 = true := by decide +kernel
private theorem block_1694 : block 1694 = true := by decide +kernel
private theorem block_1695 : block 1695 = true := by decide +kernel
private theorem block_1696 : block 1696 = true := by decide +kernel
private theorem block_1697 : block 1697 = true := by decide +kernel
private theorem block_1698 : block 1698 = true := by decide +kernel
private theorem block_1699 : block 1699 = true := by decide +kernel
private theorem block_1700 : block 1700 = true := by decide +kernel

theorem checked_S188 (b : ℕ) (hl : 1692 ≤ b) (hh : b < 1701) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1692 ∨ b = 1693 ∨ b = 1694 ∨ b = 1695 ∨ b = 1696 ∨ b = 1697 ∨ b = 1698 ∨ b = 1699 ∨ b = 1700 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1692
  · exact block_1693
  · exact block_1694
  · exact block_1695
  · exact block_1696
  · exact block_1697
  · exact block_1698
  · exact block_1699
  · exact block_1700

end BFAsymptotic.ExactNode.CachedNode16
