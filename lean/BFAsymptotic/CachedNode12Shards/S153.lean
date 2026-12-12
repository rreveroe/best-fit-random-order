import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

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

theorem checked_S153 (b : ℕ) (hl : 1530 ≤ b) (hh : b < 1540) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1530 ∨ b = 1531 ∨ b = 1532 ∨ b = 1533 ∨ b = 1534 ∨ b = 1535 ∨ b = 1536 ∨ b = 1537 ∨ b = 1538 ∨ b = 1539 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end BFAsymptotic.ExactNode.CachedNode12
