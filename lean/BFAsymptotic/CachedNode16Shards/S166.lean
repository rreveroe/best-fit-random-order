import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1494 : block 1494 = true := by decide +kernel
private theorem block_1495 : block 1495 = true := by decide +kernel
private theorem block_1496 : block 1496 = true := by decide +kernel
private theorem block_1497 : block 1497 = true := by decide +kernel
private theorem block_1498 : block 1498 = true := by decide +kernel
private theorem block_1499 : block 1499 = true := by decide +kernel
private theorem block_1500 : block 1500 = true := by decide +kernel
private theorem block_1501 : block 1501 = true := by decide +kernel
private theorem block_1502 : block 1502 = true := by decide +kernel

theorem checked_S166 (b : ℕ) (hl : 1494 ≤ b) (hh : b < 1503) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1494 ∨ b = 1495 ∨ b = 1496 ∨ b = 1497 ∨ b = 1498 ∨ b = 1499 ∨ b = 1500 ∨ b = 1501 ∨ b = 1502 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1494
  · exact block_1495
  · exact block_1496
  · exact block_1497
  · exact block_1498
  · exact block_1499
  · exact block_1500
  · exact block_1501
  · exact block_1502

end BFAsymptotic.ExactNode.CachedNode16
