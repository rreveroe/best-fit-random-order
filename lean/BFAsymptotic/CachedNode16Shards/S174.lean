import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1566 : block 1566 = true := by decide +kernel
private theorem block_1567 : block 1567 = true := by decide +kernel
private theorem block_1568 : block 1568 = true := by decide +kernel
private theorem block_1569 : block 1569 = true := by decide +kernel
private theorem block_1570 : block 1570 = true := by decide +kernel
private theorem block_1571 : block 1571 = true := by decide +kernel
private theorem block_1572 : block 1572 = true := by decide +kernel
private theorem block_1573 : block 1573 = true := by decide +kernel
private theorem block_1574 : block 1574 = true := by decide +kernel

theorem checked_S174 (b : ℕ) (hl : 1566 ≤ b) (hh : b < 1575) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1566 ∨ b = 1567 ∨ b = 1568 ∨ b = 1569 ∨ b = 1570 ∨ b = 1571 ∨ b = 1572 ∨ b = 1573 ∨ b = 1574 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1566
  · exact block_1567
  · exact block_1568
  · exact block_1569
  · exact block_1570
  · exact block_1571
  · exact block_1572
  · exact block_1573
  · exact block_1574

end BFAsymptotic.ExactNode.CachedNode16
