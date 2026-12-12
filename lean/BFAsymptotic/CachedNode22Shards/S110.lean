import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1540 : block 1540 = true := by decide +kernel
private theorem block_1541 : block 1541 = true := by decide +kernel
private theorem block_1542 : block 1542 = true := by decide +kernel
private theorem block_1543 : block 1543 = true := by decide +kernel
private theorem block_1544 : block 1544 = true := by decide +kernel
private theorem block_1545 : block 1545 = true := by decide +kernel
private theorem block_1546 : block 1546 = true := by decide +kernel
private theorem block_1547 : block 1547 = true := by decide +kernel
private theorem block_1548 : block 1548 = true := by decide +kernel
private theorem block_1549 : block 1549 = true := by decide +kernel
private theorem block_1550 : block 1550 = true := by decide +kernel
private theorem block_1551 : block 1551 = true := by decide +kernel
private theorem block_1552 : block 1552 = true := by decide +kernel
private theorem block_1553 : block 1553 = true := by decide +kernel

theorem checked_S110 (b : ℕ) (hl : 1540 ≤ b) (hh : b < 1554) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1540 ∨ b = 1541 ∨ b = 1542 ∨ b = 1543 ∨ b = 1544 ∨ b = 1545 ∨ b = 1546 ∨ b = 1547 ∨ b = 1548 ∨ b = 1549 ∨ b = 1550 ∨ b = 1551 ∨ b = 1552 ∨ b = 1553 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1540
  · exact block_1541
  · exact block_1542
  · exact block_1543
  · exact block_1544
  · exact block_1545
  · exact block_1546
  · exact block_1547
  · exact block_1548
  · exact block_1549
  · exact block_1550
  · exact block_1551
  · exact block_1552
  · exact block_1553

end BFAsymptotic.ExactNode.CachedNode22
