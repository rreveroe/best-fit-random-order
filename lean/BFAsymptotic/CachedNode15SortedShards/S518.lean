import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3626 : block 3626 = true := by decide +kernel
private theorem block_3627 : block 3627 = true := by decide +kernel
private theorem block_3628 : block 3628 = true := by decide +kernel
private theorem block_3629 : block 3629 = true := by decide +kernel
private theorem block_3630 : block 3630 = true := by decide +kernel
private theorem block_3631 : block 3631 = true := by decide +kernel
private theorem block_3632 : block 3632 = true := by decide +kernel

theorem checked_S518 (b : ℕ) (hl : 3626 ≤ b) (hh : b < 3633) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3626 ∨ b = 3627 ∨ b = 3628 ∨ b = 3629 ∨ b = 3630 ∨ b = 3631 ∨ b = 3632 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3626
  · exact block_3627
  · exact block_3628
  · exact block_3629
  · exact block_3630
  · exact block_3631
  · exact block_3632

end BFAsymptotic.ExactNode.CachedNode15Sorted
