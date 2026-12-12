import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2737 : block 2737 = true := by decide +kernel
private theorem block_2738 : block 2738 = true := by decide +kernel
private theorem block_2739 : block 2739 = true := by decide +kernel
private theorem block_2740 : block 2740 = true := by decide +kernel
private theorem block_2741 : block 2741 = true := by decide +kernel
private theorem block_2742 : block 2742 = true := by decide +kernel
private theorem block_2743 : block 2743 = true := by decide +kernel

theorem checked_S391 (b : ℕ) (hl : 2737 ≤ b) (hh : b < 2744) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2737 ∨ b = 2738 ∨ b = 2739 ∨ b = 2740 ∨ b = 2741 ∨ b = 2742 ∨ b = 2743 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2737
  · exact block_2738
  · exact block_2739
  · exact block_2740
  · exact block_2741
  · exact block_2742
  · exact block_2743

end BFAsymptotic.ExactNode.CachedNode15Sorted
