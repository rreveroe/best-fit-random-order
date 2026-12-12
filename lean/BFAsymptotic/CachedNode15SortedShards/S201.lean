import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1407 : block 1407 = true := by decide +kernel
private theorem block_1408 : block 1408 = true := by decide +kernel
private theorem block_1409 : block 1409 = true := by decide +kernel
private theorem block_1410 : block 1410 = true := by decide +kernel
private theorem block_1411 : block 1411 = true := by decide +kernel
private theorem block_1412 : block 1412 = true := by decide +kernel
private theorem block_1413 : block 1413 = true := by decide +kernel

theorem checked_S201 (b : ℕ) (hl : 1407 ≤ b) (hh : b < 1414) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1407 ∨ b = 1408 ∨ b = 1409 ∨ b = 1410 ∨ b = 1411 ∨ b = 1412 ∨ b = 1413 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1407
  · exact block_1408
  · exact block_1409
  · exact block_1410
  · exact block_1411
  · exact block_1412
  · exact block_1413

end BFAsymptotic.ExactNode.CachedNode15Sorted
