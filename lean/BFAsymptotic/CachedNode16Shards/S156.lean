import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1404 : block 1404 = true := by decide +kernel
private theorem block_1405 : block 1405 = true := by decide +kernel
private theorem block_1406 : block 1406 = true := by decide +kernel
private theorem block_1407 : block 1407 = true := by decide +kernel
private theorem block_1408 : block 1408 = true := by decide +kernel
private theorem block_1409 : block 1409 = true := by decide +kernel
private theorem block_1410 : block 1410 = true := by decide +kernel
private theorem block_1411 : block 1411 = true := by decide +kernel
private theorem block_1412 : block 1412 = true := by decide +kernel

theorem checked_S156 (b : ℕ) (hl : 1404 ≤ b) (hh : b < 1413) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1404 ∨ b = 1405 ∨ b = 1406 ∨ b = 1407 ∨ b = 1408 ∨ b = 1409 ∨ b = 1410 ∨ b = 1411 ∨ b = 1412 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1404
  · exact block_1405
  · exact block_1406
  · exact block_1407
  · exact block_1408
  · exact block_1409
  · exact block_1410
  · exact block_1411
  · exact block_1412

end BFAsymptotic.ExactNode.CachedNode16
