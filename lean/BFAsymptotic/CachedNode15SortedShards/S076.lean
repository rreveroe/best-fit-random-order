import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_532 : block 532 = true := by decide +kernel
private theorem block_533 : block 533 = true := by decide +kernel
private theorem block_534 : block 534 = true := by decide +kernel
private theorem block_535 : block 535 = true := by decide +kernel
private theorem block_536 : block 536 = true := by decide +kernel
private theorem block_537 : block 537 = true := by decide +kernel
private theorem block_538 : block 538 = true := by decide +kernel

theorem checked_S076 (b : ℕ) (hl : 532 ≤ b) (hh : b < 539) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 532 ∨ b = 533 ∨ b = 534 ∨ b = 535 ∨ b = 536 ∨ b = 537 ∨ b = 538 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_532
  · exact block_533
  · exact block_534
  · exact block_535
  · exact block_536
  · exact block_537
  · exact block_538

end BFAsymptotic.ExactNode.CachedNode15Sorted
