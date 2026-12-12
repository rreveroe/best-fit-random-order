import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_738 : block 738 = true := by decide +kernel
private theorem block_739 : block 739 = true := by decide +kernel
private theorem block_740 : block 740 = true := by decide +kernel
private theorem block_741 : block 741 = true := by decide +kernel
private theorem block_742 : block 742 = true := by decide +kernel
private theorem block_743 : block 743 = true := by decide +kernel
private theorem block_744 : block 744 = true := by decide +kernel
private theorem block_745 : block 745 = true := by decide +kernel
private theorem block_746 : block 746 = true := by decide +kernel

theorem checked_S082 (b : ℕ) (hl : 738 ≤ b) (hh : b < 747) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 738 ∨ b = 739 ∨ b = 740 ∨ b = 741 ∨ b = 742 ∨ b = 743 ∨ b = 744 ∨ b = 745 ∨ b = 746 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_738
  · exact block_739
  · exact block_740
  · exact block_741
  · exact block_742
  · exact block_743
  · exact block_744
  · exact block_745
  · exact block_746

end BFAsymptotic.ExactNode.CachedNode16
