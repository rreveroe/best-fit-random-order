import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2786 : block 2786 = true := by decide +kernel
private theorem block_2787 : block 2787 = true := by decide +kernel
private theorem block_2788 : block 2788 = true := by decide +kernel
private theorem block_2789 : block 2789 = true := by decide +kernel
private theorem block_2790 : block 2790 = true := by decide +kernel
private theorem block_2791 : block 2791 = true := by decide +kernel
private theorem block_2792 : block 2792 = true := by decide +kernel

theorem checked_S398 (b : ℕ) (hl : 2786 ≤ b) (hh : b < 2793) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2786 ∨ b = 2787 ∨ b = 2788 ∨ b = 2789 ∨ b = 2790 ∨ b = 2791 ∨ b = 2792 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2786
  · exact block_2787
  · exact block_2788
  · exact block_2789
  · exact block_2790
  · exact block_2791
  · exact block_2792

end BFAsymptotic.ExactNode.CachedNode15Sorted
