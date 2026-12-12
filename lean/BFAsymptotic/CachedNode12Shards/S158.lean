import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1580 : block 1580 = true := by decide +kernel
private theorem block_1581 : block 1581 = true := by decide +kernel
private theorem block_1582 : block 1582 = true := by decide +kernel
private theorem block_1583 : block 1583 = true := by decide +kernel
private theorem block_1584 : block 1584 = true := by decide +kernel
private theorem block_1585 : block 1585 = true := by decide +kernel
private theorem block_1586 : block 1586 = true := by decide +kernel
private theorem block_1587 : block 1587 = true := by decide +kernel
private theorem block_1588 : block 1588 = true := by decide +kernel
private theorem block_1589 : block 1589 = true := by decide +kernel

theorem checked_S158 (b : ℕ) (hl : 1580 ≤ b) (hh : b < 1590) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1580 ∨ b = 1581 ∨ b = 1582 ∨ b = 1583 ∨ b = 1584 ∨ b = 1585 ∨ b = 1586 ∨ b = 1587 ∨ b = 1588 ∨ b = 1589 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1580
  · exact block_1581
  · exact block_1582
  · exact block_1583
  · exact block_1584
  · exact block_1585
  · exact block_1586
  · exact block_1587
  · exact block_1588
  · exact block_1589

end BFAsymptotic.ExactNode.CachedNode12
