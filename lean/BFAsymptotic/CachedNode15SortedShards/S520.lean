import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3640 : block 3640 = true := by decide +kernel
private theorem block_3641 : block 3641 = true := by decide +kernel
private theorem block_3642 : block 3642 = true := by decide +kernel
private theorem block_3643 : block 3643 = true := by decide +kernel
private theorem block_3644 : block 3644 = true := by decide +kernel
private theorem block_3645 : block 3645 = true := by decide +kernel
private theorem block_3646 : block 3646 = true := by decide +kernel

theorem checked_S520 (b : ℕ) (hl : 3640 ≤ b) (hh : b < 3647) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3640 ∨ b = 3641 ∨ b = 3642 ∨ b = 3643 ∨ b = 3644 ∨ b = 3645 ∨ b = 3646 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3640
  · exact block_3641
  · exact block_3642
  · exact block_3643
  · exact block_3644
  · exact block_3645
  · exact block_3646

end BFAsymptotic.ExactNode.CachedNode15Sorted
