import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1584 : block 1584 = true := by decide +kernel
private theorem block_1585 : block 1585 = true := by decide +kernel
private theorem block_1586 : block 1586 = true := by decide +kernel
private theorem block_1587 : block 1587 = true := by decide +kernel
private theorem block_1588 : block 1588 = true := by decide +kernel
private theorem block_1589 : block 1589 = true := by decide +kernel
private theorem block_1590 : block 1590 = true := by decide +kernel
private theorem block_1591 : block 1591 = true := by decide +kernel
private theorem block_1592 : block 1592 = true := by decide +kernel

theorem checked_S176 (b : ℕ) (hl : 1584 ≤ b) (hh : b < 1593) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1584 ∨ b = 1585 ∨ b = 1586 ∨ b = 1587 ∨ b = 1588 ∨ b = 1589 ∨ b = 1590 ∨ b = 1591 ∨ b = 1592 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1584
  · exact block_1585
  · exact block_1586
  · exact block_1587
  · exact block_1588
  · exact block_1589
  · exact block_1590
  · exact block_1591
  · exact block_1592

end BFAsymptotic.ExactNode.CachedNode16
