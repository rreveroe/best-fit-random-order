import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2716 : block 2716 = true := by decide +kernel
private theorem block_2717 : block 2717 = true := by decide +kernel
private theorem block_2718 : block 2718 = true := by decide +kernel
private theorem block_2719 : block 2719 = true := by decide +kernel
private theorem block_2720 : block 2720 = true := by decide +kernel
private theorem block_2721 : block 2721 = true := by decide +kernel
private theorem block_2722 : block 2722 = true := by decide +kernel

theorem checked_S388 (b : ℕ) (hl : 2716 ≤ b) (hh : b < 2723) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2716 ∨ b = 2717 ∨ b = 2718 ∨ b = 2719 ∨ b = 2720 ∨ b = 2721 ∨ b = 2722 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2716
  · exact block_2717
  · exact block_2718
  · exact block_2719
  · exact block_2720
  · exact block_2721
  · exact block_2722

end BFAsymptotic.ExactNode.CachedNode15Sorted
