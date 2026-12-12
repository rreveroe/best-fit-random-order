import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3598 : block 3598 = true := by decide +kernel
private theorem block_3599 : block 3599 = true := by decide +kernel
private theorem block_3600 : block 3600 = true := by decide +kernel
private theorem block_3601 : block 3601 = true := by decide +kernel
private theorem block_3602 : block 3602 = true := by decide +kernel
private theorem block_3603 : block 3603 = true := by decide +kernel
private theorem block_3604 : block 3604 = true := by decide +kernel

theorem checked_S514 (b : ℕ) (hl : 3598 ≤ b) (hh : b < 3605) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3598 ∨ b = 3599 ∨ b = 3600 ∨ b = 3601 ∨ b = 3602 ∨ b = 3603 ∨ b = 3604 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3598
  · exact block_3599
  · exact block_3600
  · exact block_3601
  · exact block_3602
  · exact block_3603
  · exact block_3604

end BFAsymptotic.ExactNode.CachedNode15Sorted
