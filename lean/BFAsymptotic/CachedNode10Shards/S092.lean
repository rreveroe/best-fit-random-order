import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_736 : block 736 = true := by decide +kernel
private theorem block_737 : block 737 = true := by decide +kernel
private theorem block_738 : block 738 = true := by decide +kernel
private theorem block_739 : block 739 = true := by decide +kernel
private theorem block_740 : block 740 = true := by decide +kernel
private theorem block_741 : block 741 = true := by decide +kernel
private theorem block_742 : block 742 = true := by decide +kernel
private theorem block_743 : block 743 = true := by decide +kernel

theorem checked_S092 (b : ℕ) (hl : 736 ≤ b) (hh : b < 744) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 736 ∨ b = 737 ∨ b = 738 ∨ b = 739 ∨ b = 740 ∨ b = 741 ∨ b = 742 ∨ b = 743 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_736
  · exact block_737
  · exact block_738
  · exact block_739
  · exact block_740
  · exact block_741
  · exact block_742
  · exact block_743

end BFAsymptotic.ExactNode.CachedNode10
