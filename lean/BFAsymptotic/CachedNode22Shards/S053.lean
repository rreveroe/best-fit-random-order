import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_749 : block 749 = true := by decide +kernel
private theorem block_750 : block 750 = true := by decide +kernel
private theorem block_751 : block 751 = true := by decide +kernel
private theorem block_752 : block 752 = true := by decide +kernel
private theorem block_753 : block 753 = true := by decide +kernel
private theorem block_754 : block 754 = true := by decide +kernel
private theorem block_755 : block 755 = true := by decide +kernel

theorem checked_S053 (b : ℕ) (hl : 742 ≤ b) (hh : b < 756) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 742 ∨ b = 743 ∨ b = 744 ∨ b = 745 ∨ b = 746 ∨ b = 747 ∨ b = 748 ∨ b = 749 ∨ b = 750 ∨ b = 751 ∨ b = 752 ∨ b = 753 ∨ b = 754 ∨ b = 755 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_742
  · exact block_743
  · exact block_744
  · exact block_745
  · exact block_746
  · exact block_747
  · exact block_748
  · exact block_749
  · exact block_750
  · exact block_751
  · exact block_752
  · exact block_753
  · exact block_754
  · exact block_755

end BFAsymptotic.ExactNode.CachedNode22
