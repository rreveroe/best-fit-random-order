import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_651 : block 651 = true := by decide +kernel
private theorem block_652 : block 652 = true := by decide +kernel
private theorem block_653 : block 653 = true := by decide +kernel
private theorem block_654 : block 654 = true := by decide +kernel
private theorem block_655 : block 655 = true := by decide +kernel
private theorem block_656 : block 656 = true := by decide +kernel
private theorem block_657 : block 657 = true := by decide +kernel

theorem checked_S093 (b : ℕ) (hl : 651 ≤ b) (hh : b < 658) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 651 ∨ b = 652 ∨ b = 653 ∨ b = 654 ∨ b = 655 ∨ b = 656 ∨ b = 657 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_651
  · exact block_652
  · exact block_653
  · exact block_654
  · exact block_655
  · exact block_656
  · exact block_657

end BFAsymptotic.ExactNode.CachedNode15Sorted
