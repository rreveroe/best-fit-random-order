import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1548 : block 1548 = true := by decide +kernel
private theorem block_1549 : block 1549 = true := by decide +kernel
private theorem block_1550 : block 1550 = true := by decide +kernel
private theorem block_1551 : block 1551 = true := by decide +kernel
private theorem block_1552 : block 1552 = true := by decide +kernel
private theorem block_1553 : block 1553 = true := by decide +kernel
private theorem block_1554 : block 1554 = true := by decide +kernel
private theorem block_1555 : block 1555 = true := by decide +kernel
private theorem block_1556 : block 1556 = true := by decide +kernel

theorem checked_S172 (b : ℕ) (hl : 1548 ≤ b) (hh : b < 1557) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1548 ∨ b = 1549 ∨ b = 1550 ∨ b = 1551 ∨ b = 1552 ∨ b = 1553 ∨ b = 1554 ∨ b = 1555 ∨ b = 1556 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1548
  · exact block_1549
  · exact block_1550
  · exact block_1551
  · exact block_1552
  · exact block_1553
  · exact block_1554
  · exact block_1555
  · exact block_1556

end BFAsymptotic.ExactNode.CachedNode16
