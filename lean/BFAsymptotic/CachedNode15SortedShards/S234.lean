import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1638 : block 1638 = true := by decide +kernel
private theorem block_1639 : block 1639 = true := by decide +kernel
private theorem block_1640 : block 1640 = true := by decide +kernel
private theorem block_1641 : block 1641 = true := by decide +kernel
private theorem block_1642 : block 1642 = true := by decide +kernel
private theorem block_1643 : block 1643 = true := by decide +kernel
private theorem block_1644 : block 1644 = true := by decide +kernel

theorem checked_S234 (b : ℕ) (hl : 1638 ≤ b) (hh : b < 1645) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1638 ∨ b = 1639 ∨ b = 1640 ∨ b = 1641 ∨ b = 1642 ∨ b = 1643 ∨ b = 1644 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1638
  · exact block_1639
  · exact block_1640
  · exact block_1641
  · exact block_1642
  · exact block_1643
  · exact block_1644

end BFAsymptotic.ExactNode.CachedNode15Sorted
