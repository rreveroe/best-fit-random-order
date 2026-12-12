import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1624 : block 1624 = true := by decide +kernel
private theorem block_1625 : block 1625 = true := by decide +kernel
private theorem block_1626 : block 1626 = true := by decide +kernel
private theorem block_1627 : block 1627 = true := by decide +kernel
private theorem block_1628 : block 1628 = true := by decide +kernel
private theorem block_1629 : block 1629 = true := by decide +kernel
private theorem block_1630 : block 1630 = true := by decide +kernel

theorem checked_S232 (b : ℕ) (hl : 1624 ≤ b) (hh : b < 1631) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1624 ∨ b = 1625 ∨ b = 1626 ∨ b = 1627 ∨ b = 1628 ∨ b = 1629 ∨ b = 1630 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1624
  · exact block_1625
  · exact block_1626
  · exact block_1627
  · exact block_1628
  · exact block_1629
  · exact block_1630

end BFAsymptotic.ExactNode.CachedNode15Sorted
