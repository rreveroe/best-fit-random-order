import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6748 : block 6748 = true := by decide +kernel
private theorem block_6749 : block 6749 = true := by decide +kernel
private theorem block_6750 : block 6750 = true := by decide +kernel
private theorem block_6751 : block 6751 = true := by decide +kernel
private theorem block_6752 : block 6752 = true := by decide +kernel
private theorem block_6753 : block 6753 = true := by decide +kernel
private theorem block_6754 : block 6754 = true := by decide +kernel
private theorem block_6755 : block 6755 = true := by decide +kernel
private theorem block_6756 : block 6756 = true := by decide +kernel
private theorem block_6757 : block 6757 = true := by decide +kernel
private theorem block_6758 : block 6758 = true := by decide +kernel
private theorem block_6759 : block 6759 = true := by decide +kernel
private theorem block_6760 : block 6760 = true := by decide +kernel
private theorem block_6761 : block 6761 = true := by decide +kernel

theorem checked_S482 (b : ℕ) (hl : 6748 ≤ b) (hh : b < 6762) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6748 ∨ b = 6749 ∨ b = 6750 ∨ b = 6751 ∨ b = 6752 ∨ b = 6753 ∨ b = 6754 ∨ b = 6755 ∨ b = 6756 ∨ b = 6757 ∨ b = 6758 ∨ b = 6759 ∨ b = 6760 ∨ b = 6761 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6748
  · exact block_6749
  · exact block_6750
  · exact block_6751
  · exact block_6752
  · exact block_6753
  · exact block_6754
  · exact block_6755
  · exact block_6756
  · exact block_6757
  · exact block_6758
  · exact block_6759
  · exact block_6760
  · exact block_6761

end BFAsymptotic.ExactNode.CachedNode22
