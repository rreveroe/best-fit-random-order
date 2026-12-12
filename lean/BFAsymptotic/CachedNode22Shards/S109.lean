import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1526 : block 1526 = true := by decide +kernel
private theorem block_1527 : block 1527 = true := by decide +kernel
private theorem block_1528 : block 1528 = true := by decide +kernel
private theorem block_1529 : block 1529 = true := by decide +kernel
private theorem block_1530 : block 1530 = true := by decide +kernel
private theorem block_1531 : block 1531 = true := by decide +kernel
private theorem block_1532 : block 1532 = true := by decide +kernel
private theorem block_1533 : block 1533 = true := by decide +kernel
private theorem block_1534 : block 1534 = true := by decide +kernel
private theorem block_1535 : block 1535 = true := by decide +kernel
private theorem block_1536 : block 1536 = true := by decide +kernel
private theorem block_1537 : block 1537 = true := by decide +kernel
private theorem block_1538 : block 1538 = true := by decide +kernel
private theorem block_1539 : block 1539 = true := by decide +kernel

theorem checked_S109 (b : ℕ) (hl : 1526 ≤ b) (hh : b < 1540) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1526 ∨ b = 1527 ∨ b = 1528 ∨ b = 1529 ∨ b = 1530 ∨ b = 1531 ∨ b = 1532 ∨ b = 1533 ∨ b = 1534 ∨ b = 1535 ∨ b = 1536 ∨ b = 1537 ∨ b = 1538 ∨ b = 1539 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1526
  · exact block_1527
  · exact block_1528
  · exact block_1529
  · exact block_1530
  · exact block_1531
  · exact block_1532
  · exact block_1533
  · exact block_1534
  · exact block_1535
  · exact block_1536
  · exact block_1537
  · exact block_1538
  · exact block_1539

end BFAsymptotic.ExactNode.CachedNode22
