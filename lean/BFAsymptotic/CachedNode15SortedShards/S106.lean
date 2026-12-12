import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_742 : block 742 = true := by decide +kernel
private theorem block_743 : block 743 = true := by decide +kernel
private theorem block_744 : block 744 = true := by decide +kernel
private theorem block_745 : block 745 = true := by decide +kernel
private theorem block_746 : block 746 = true := by decide +kernel
private theorem block_747 : block 747 = true := by decide +kernel
private theorem block_748 : block 748 = true := by decide +kernel

theorem checked_S106 (b : ℕ) (hl : 742 ≤ b) (hh : b < 749) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 742 ∨ b = 743 ∨ b = 744 ∨ b = 745 ∨ b = 746 ∨ b = 747 ∨ b = 748 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_742
  · exact block_743
  · exact block_744
  · exact block_745
  · exact block_746
  · exact block_747
  · exact block_748

end BFAsymptotic.ExactNode.CachedNode15Sorted
