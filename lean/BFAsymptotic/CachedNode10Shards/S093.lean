import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_744 : block 744 = true := by decide +kernel
private theorem block_745 : block 745 = true := by decide +kernel
private theorem block_746 : block 746 = true := by decide +kernel
private theorem block_747 : block 747 = true := by decide +kernel
private theorem block_748 : block 748 = true := by decide +kernel
private theorem block_749 : block 749 = true := by decide +kernel
private theorem block_750 : block 750 = true := by decide +kernel
private theorem block_751 : block 751 = true := by decide +kernel

theorem checked_S093 (b : ℕ) (hl : 744 ≤ b) (hh : b < 752) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 744 ∨ b = 745 ∨ b = 746 ∨ b = 747 ∨ b = 748 ∨ b = 749 ∨ b = 750 ∨ b = 751 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_744
  · exact block_745
  · exact block_746
  · exact block_747
  · exact block_748
  · exact block_749
  · exact block_750
  · exact block_751

end BFAsymptotic.ExactNode.CachedNode10
