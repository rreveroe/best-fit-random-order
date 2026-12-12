import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1582 : block 1582 = true := by decide +kernel
private theorem block_1583 : block 1583 = true := by decide +kernel
private theorem block_1584 : block 1584 = true := by decide +kernel
private theorem block_1585 : block 1585 = true := by decide +kernel
private theorem block_1586 : block 1586 = true := by decide +kernel
private theorem block_1587 : block 1587 = true := by decide +kernel
private theorem block_1588 : block 1588 = true := by decide +kernel

theorem checked_S226 (b : ℕ) (hl : 1582 ≤ b) (hh : b < 1589) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1582 ∨ b = 1583 ∨ b = 1584 ∨ b = 1585 ∨ b = 1586 ∨ b = 1587 ∨ b = 1588 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1582
  · exact block_1583
  · exact block_1584
  · exact block_1585
  · exact block_1586
  · exact block_1587
  · exact block_1588

end BFAsymptotic.ExactNode.CachedNode15Sorted
