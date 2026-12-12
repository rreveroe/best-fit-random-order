import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1463 : block 1463 = true := by decide +kernel
private theorem block_1464 : block 1464 = true := by decide +kernel
private theorem block_1465 : block 1465 = true := by decide +kernel
private theorem block_1466 : block 1466 = true := by decide +kernel
private theorem block_1467 : block 1467 = true := by decide +kernel
private theorem block_1468 : block 1468 = true := by decide +kernel
private theorem block_1469 : block 1469 = true := by decide +kernel

theorem checked_S209 (b : ℕ) (hl : 1463 ≤ b) (hh : b < 1470) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1463 ∨ b = 1464 ∨ b = 1465 ∨ b = 1466 ∨ b = 1467 ∨ b = 1468 ∨ b = 1469 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1463
  · exact block_1464
  · exact block_1465
  · exact block_1466
  · exact block_1467
  · exact block_1468
  · exact block_1469

end BFAsymptotic.ExactNode.CachedNode15Sorted
