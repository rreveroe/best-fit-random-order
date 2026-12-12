import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_728 : block 728 = true := by decide +kernel
private theorem block_729 : block 729 = true := by decide +kernel
private theorem block_730 : block 730 = true := by decide +kernel
private theorem block_731 : block 731 = true := by decide +kernel
private theorem block_732 : block 732 = true := by decide +kernel
private theorem block_733 : block 733 = true := by decide +kernel
private theorem block_734 : block 734 = true := by decide +kernel

theorem checked_S104 (b : ℕ) (hl : 728 ≤ b) (hh : b < 735) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 728 ∨ b = 729 ∨ b = 730 ∨ b = 731 ∨ b = 732 ∨ b = 733 ∨ b = 734 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_728
  · exact block_729
  · exact block_730
  · exact block_731
  · exact block_732
  · exact block_733
  · exact block_734

end BFAsymptotic.ExactNode.CachedNode15Sorted
