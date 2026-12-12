import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_1589 : block 1589 = true := by decide +kernel
private theorem block_1590 : block 1590 = true := by decide +kernel
private theorem block_1591 : block 1591 = true := by decide +kernel
private theorem block_1592 : block 1592 = true := by decide +kernel
private theorem block_1593 : block 1593 = true := by decide +kernel
private theorem block_1594 : block 1594 = true := by decide +kernel
private theorem block_1595 : block 1595 = true := by decide +kernel

theorem checked_S113 (b : ℕ) (hl : 1582 ≤ b) (hh : b < 1596) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1582 ∨ b = 1583 ∨ b = 1584 ∨ b = 1585 ∨ b = 1586 ∨ b = 1587 ∨ b = 1588 ∨ b = 1589 ∨ b = 1590 ∨ b = 1591 ∨ b = 1592 ∨ b = 1593 ∨ b = 1594 ∨ b = 1595 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1582
  · exact block_1583
  · exact block_1584
  · exact block_1585
  · exact block_1586
  · exact block_1587
  · exact block_1588
  · exact block_1589
  · exact block_1590
  · exact block_1591
  · exact block_1592
  · exact block_1593
  · exact block_1594
  · exact block_1595

end BFAsymptotic.ExactNode.CachedNode22
