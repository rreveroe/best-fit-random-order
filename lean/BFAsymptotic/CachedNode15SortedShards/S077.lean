import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_539 : block 539 = true := by decide +kernel
private theorem block_540 : block 540 = true := by decide +kernel
private theorem block_541 : block 541 = true := by decide +kernel
private theorem block_542 : block 542 = true := by decide +kernel
private theorem block_543 : block 543 = true := by decide +kernel
private theorem block_544 : block 544 = true := by decide +kernel
private theorem block_545 : block 545 = true := by decide +kernel

theorem checked_S077 (b : ℕ) (hl : 539 ≤ b) (hh : b < 546) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 539 ∨ b = 540 ∨ b = 541 ∨ b = 542 ∨ b = 543 ∨ b = 544 ∨ b = 545 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_539
  · exact block_540
  · exact block_541
  · exact block_542
  · exact block_543
  · exact block_544
  · exact block_545

end BFAsymptotic.ExactNode.CachedNode15Sorted
