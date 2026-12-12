import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2779 : block 2779 = true := by decide +kernel
private theorem block_2780 : block 2780 = true := by decide +kernel
private theorem block_2781 : block 2781 = true := by decide +kernel
private theorem block_2782 : block 2782 = true := by decide +kernel
private theorem block_2783 : block 2783 = true := by decide +kernel
private theorem block_2784 : block 2784 = true := by decide +kernel
private theorem block_2785 : block 2785 = true := by decide +kernel

theorem checked_S397 (b : ℕ) (hl : 2779 ≤ b) (hh : b < 2786) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2779 ∨ b = 2780 ∨ b = 2781 ∨ b = 2782 ∨ b = 2783 ∨ b = 2784 ∨ b = 2785 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2779
  · exact block_2780
  · exact block_2781
  · exact block_2782
  · exact block_2783
  · exact block_2784
  · exact block_2785

end BFAsymptotic.ExactNode.CachedNode15Sorted
