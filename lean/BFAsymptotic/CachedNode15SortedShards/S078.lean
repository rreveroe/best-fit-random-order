import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_546 : block 546 = true := by decide +kernel
private theorem block_547 : block 547 = true := by decide +kernel
private theorem block_548 : block 548 = true := by decide +kernel
private theorem block_549 : block 549 = true := by decide +kernel
private theorem block_550 : block 550 = true := by decide +kernel
private theorem block_551 : block 551 = true := by decide +kernel
private theorem block_552 : block 552 = true := by decide +kernel

theorem checked_S078 (b : ℕ) (hl : 546 ≤ b) (hh : b < 553) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 546 ∨ b = 547 ∨ b = 548 ∨ b = 549 ∨ b = 550 ∨ b = 551 ∨ b = 552 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_546
  · exact block_547
  · exact block_548
  · exact block_549
  · exact block_550
  · exact block_551
  · exact block_552

end BFAsymptotic.ExactNode.CachedNode15Sorted
