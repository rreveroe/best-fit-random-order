import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1467 : block 1467 = true := by decide +kernel
private theorem block_1468 : block 1468 = true := by decide +kernel
private theorem block_1469 : block 1469 = true := by decide +kernel
private theorem block_1470 : block 1470 = true := by decide +kernel
private theorem block_1471 : block 1471 = true := by decide +kernel
private theorem block_1472 : block 1472 = true := by decide +kernel
private theorem block_1473 : block 1473 = true := by decide +kernel
private theorem block_1474 : block 1474 = true := by decide +kernel
private theorem block_1475 : block 1475 = true := by decide +kernel

theorem checked_S163 (b : ℕ) (hl : 1467 ≤ b) (hh : b < 1476) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1467 ∨ b = 1468 ∨ b = 1469 ∨ b = 1470 ∨ b = 1471 ∨ b = 1472 ∨ b = 1473 ∨ b = 1474 ∨ b = 1475 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1467
  · exact block_1468
  · exact block_1469
  · exact block_1470
  · exact block_1471
  · exact block_1472
  · exact block_1473
  · exact block_1474
  · exact block_1475

end BFAsymptotic.ExactNode.CachedNode16
