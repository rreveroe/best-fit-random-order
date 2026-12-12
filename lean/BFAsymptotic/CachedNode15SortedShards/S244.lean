import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S244 (b : ℕ) (hl : 1708 ≤ b) (hh : b < 1715) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1708 ∨ b = 1709 ∨ b = 1710 ∨ b = 1711 ∨ b = 1712 ∨ b = 1713 ∨ b = 1714 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1708
  · exact block_1709
  · exact block_1710
  · exact block_1711
  · exact block_1712
  · exact block_1713
  · exact block_1714

end BFAsymptotic.ExactNode.CachedNode15Sorted
