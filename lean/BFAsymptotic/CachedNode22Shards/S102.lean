import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1428 : block 1428 = true := by decide +kernel
private theorem block_1429 : block 1429 = true := by decide +kernel
private theorem block_1430 : block 1430 = true := by decide +kernel
private theorem block_1431 : block 1431 = true := by decide +kernel
private theorem block_1432 : block 1432 = true := by decide +kernel
private theorem block_1433 : block 1433 = true := by decide +kernel
private theorem block_1434 : block 1434 = true := by decide +kernel
private theorem block_1435 : block 1435 = true := by decide +kernel
private theorem block_1436 : block 1436 = true := by decide +kernel
private theorem block_1437 : block 1437 = true := by decide +kernel
private theorem block_1438 : block 1438 = true := by decide +kernel
private theorem block_1439 : block 1439 = true := by decide +kernel
private theorem block_1440 : block 1440 = true := by decide +kernel
private theorem block_1441 : block 1441 = true := by decide +kernel

theorem checked_S102 (b : ℕ) (hl : 1428 ≤ b) (hh : b < 1442) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1428 ∨ b = 1429 ∨ b = 1430 ∨ b = 1431 ∨ b = 1432 ∨ b = 1433 ∨ b = 1434 ∨ b = 1435 ∨ b = 1436 ∨ b = 1437 ∨ b = 1438 ∨ b = 1439 ∨ b = 1440 ∨ b = 1441 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1428
  · exact block_1429
  · exact block_1430
  · exact block_1431
  · exact block_1432
  · exact block_1433
  · exact block_1434
  · exact block_1435
  · exact block_1436
  · exact block_1437
  · exact block_1438
  · exact block_1439
  · exact block_1440
  · exact block_1441

end BFAsymptotic.ExactNode.CachedNode22
