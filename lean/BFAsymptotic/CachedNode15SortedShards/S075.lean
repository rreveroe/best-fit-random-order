import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_525 : block 525 = true := by decide +kernel
private theorem block_526 : block 526 = true := by decide +kernel
private theorem block_527 : block 527 = true := by decide +kernel
private theorem block_528 : block 528 = true := by decide +kernel
private theorem block_529 : block 529 = true := by decide +kernel
private theorem block_530 : block 530 = true := by decide +kernel
private theorem block_531 : block 531 = true := by decide +kernel

theorem checked_S075 (b : ℕ) (hl : 525 ≤ b) (hh : b < 532) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 525 ∨ b = 526 ∨ b = 527 ∨ b = 528 ∨ b = 529 ∨ b = 530 ∨ b = 531 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_525
  · exact block_526
  · exact block_527
  · exact block_528
  · exact block_529
  · exact block_530
  · exact block_531

end BFAsymptotic.ExactNode.CachedNode15Sorted
