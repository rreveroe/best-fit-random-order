import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1456 : block 1456 = true := by decide +kernel
private theorem block_1457 : block 1457 = true := by decide +kernel
private theorem block_1458 : block 1458 = true := by decide +kernel
private theorem block_1459 : block 1459 = true := by decide +kernel
private theorem block_1460 : block 1460 = true := by decide +kernel
private theorem block_1461 : block 1461 = true := by decide +kernel
private theorem block_1462 : block 1462 = true := by decide +kernel
private theorem block_1463 : block 1463 = true := by decide +kernel
private theorem block_1464 : block 1464 = true := by decide +kernel
private theorem block_1465 : block 1465 = true := by decide +kernel
private theorem block_1466 : block 1466 = true := by decide +kernel
private theorem block_1467 : block 1467 = true := by decide +kernel
private theorem block_1468 : block 1468 = true := by decide +kernel
private theorem block_1469 : block 1469 = true := by decide +kernel

theorem checked_S104 (b : ℕ) (hl : 1456 ≤ b) (hh : b < 1470) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1456 ∨ b = 1457 ∨ b = 1458 ∨ b = 1459 ∨ b = 1460 ∨ b = 1461 ∨ b = 1462 ∨ b = 1463 ∨ b = 1464 ∨ b = 1465 ∨ b = 1466 ∨ b = 1467 ∨ b = 1468 ∨ b = 1469 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1456
  · exact block_1457
  · exact block_1458
  · exact block_1459
  · exact block_1460
  · exact block_1461
  · exact block_1462
  · exact block_1463
  · exact block_1464
  · exact block_1465
  · exact block_1466
  · exact block_1467
  · exact block_1468
  · exact block_1469

end BFAsymptotic.ExactNode.CachedNode22
