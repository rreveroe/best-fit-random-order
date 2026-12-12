import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1442 : block 1442 = true := by decide +kernel
private theorem block_1443 : block 1443 = true := by decide +kernel
private theorem block_1444 : block 1444 = true := by decide +kernel
private theorem block_1445 : block 1445 = true := by decide +kernel
private theorem block_1446 : block 1446 = true := by decide +kernel
private theorem block_1447 : block 1447 = true := by decide +kernel
private theorem block_1448 : block 1448 = true := by decide +kernel
private theorem block_1449 : block 1449 = true := by decide +kernel
private theorem block_1450 : block 1450 = true := by decide +kernel
private theorem block_1451 : block 1451 = true := by decide +kernel
private theorem block_1452 : block 1452 = true := by decide +kernel
private theorem block_1453 : block 1453 = true := by decide +kernel
private theorem block_1454 : block 1454 = true := by decide +kernel
private theorem block_1455 : block 1455 = true := by decide +kernel

theorem checked_S103 (b : ℕ) (hl : 1442 ≤ b) (hh : b < 1456) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1442 ∨ b = 1443 ∨ b = 1444 ∨ b = 1445 ∨ b = 1446 ∨ b = 1447 ∨ b = 1448 ∨ b = 1449 ∨ b = 1450 ∨ b = 1451 ∨ b = 1452 ∨ b = 1453 ∨ b = 1454 ∨ b = 1455 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1442
  · exact block_1443
  · exact block_1444
  · exact block_1445
  · exact block_1446
  · exact block_1447
  · exact block_1448
  · exact block_1449
  · exact block_1450
  · exact block_1451
  · exact block_1452
  · exact block_1453
  · exact block_1454
  · exact block_1455

end BFAsymptotic.ExactNode.CachedNode22
