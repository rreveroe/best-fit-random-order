import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1602 : block 1602 = true := by decide +kernel
private theorem block_1603 : block 1603 = true := by decide +kernel
private theorem block_1604 : block 1604 = true := by decide +kernel
private theorem block_1605 : block 1605 = true := by decide +kernel
private theorem block_1606 : block 1606 = true := by decide +kernel
private theorem block_1607 : block 1607 = true := by decide +kernel
private theorem block_1608 : block 1608 = true := by decide +kernel
private theorem block_1609 : block 1609 = true := by decide +kernel
private theorem block_1610 : block 1610 = true := by decide +kernel

theorem checked_S178 (b : ℕ) (hl : 1602 ≤ b) (hh : b < 1611) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1602 ∨ b = 1603 ∨ b = 1604 ∨ b = 1605 ∨ b = 1606 ∨ b = 1607 ∨ b = 1608 ∨ b = 1609 ∨ b = 1610 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1602
  · exact block_1603
  · exact block_1604
  · exact block_1605
  · exact block_1606
  · exact block_1607
  · exact block_1608
  · exact block_1609
  · exact block_1610

end BFAsymptotic.ExactNode.CachedNode16
