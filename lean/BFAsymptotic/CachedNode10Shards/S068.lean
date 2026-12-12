import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_544 : block 544 = true := by decide +kernel
private theorem block_545 : block 545 = true := by decide +kernel
private theorem block_546 : block 546 = true := by decide +kernel
private theorem block_547 : block 547 = true := by decide +kernel
private theorem block_548 : block 548 = true := by decide +kernel
private theorem block_549 : block 549 = true := by decide +kernel
private theorem block_550 : block 550 = true := by decide +kernel
private theorem block_551 : block 551 = true := by decide +kernel

theorem checked_S068 (b : ℕ) (hl : 544 ≤ b) (hh : b < 552) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 544 ∨ b = 545 ∨ b = 546 ∨ b = 547 ∨ b = 548 ∨ b = 549 ∨ b = 550 ∨ b = 551 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_544
  · exact block_545
  · exact block_546
  · exact block_547
  · exact block_548
  · exact block_549
  · exact block_550
  · exact block_551

end BFAsymptotic.ExactNode.CachedNode10
