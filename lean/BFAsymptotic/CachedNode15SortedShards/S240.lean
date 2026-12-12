import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S240 (b : ℕ) (hl : 1680 ≤ b) (hh : b < 1687) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1680 ∨ b = 1681 ∨ b = 1682 ∨ b = 1683 ∨ b = 1684 ∨ b = 1685 ∨ b = 1686 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1680
  · exact block_1681
  · exact block_1682
  · exact block_1683
  · exact block_1684
  · exact block_1685
  · exact block_1686

end BFAsymptotic.ExactNode.CachedNode15Sorted
