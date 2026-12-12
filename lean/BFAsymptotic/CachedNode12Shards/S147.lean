import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1470 : block 1470 = true := by decide +kernel
private theorem block_1471 : block 1471 = true := by decide +kernel
private theorem block_1472 : block 1472 = true := by decide +kernel
private theorem block_1473 : block 1473 = true := by decide +kernel
private theorem block_1474 : block 1474 = true := by decide +kernel
private theorem block_1475 : block 1475 = true := by decide +kernel
private theorem block_1476 : block 1476 = true := by decide +kernel
private theorem block_1477 : block 1477 = true := by decide +kernel
private theorem block_1478 : block 1478 = true := by decide +kernel
private theorem block_1479 : block 1479 = true := by decide +kernel

theorem checked_S147 (b : ℕ) (hl : 1470 ≤ b) (hh : b < 1480) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1470 ∨ b = 1471 ∨ b = 1472 ∨ b = 1473 ∨ b = 1474 ∨ b = 1475 ∨ b = 1476 ∨ b = 1477 ∨ b = 1478 ∨ b = 1479 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1470
  · exact block_1471
  · exact block_1472
  · exact block_1473
  · exact block_1474
  · exact block_1475
  · exact block_1476
  · exact block_1477
  · exact block_1478
  · exact block_1479

end BFAsymptotic.ExactNode.CachedNode12
