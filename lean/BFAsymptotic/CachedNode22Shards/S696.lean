import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9744 : block 9744 = true := by decide +kernel
private theorem block_9745 : block 9745 = true := by decide +kernel
private theorem block_9746 : block 9746 = true := by decide +kernel
private theorem block_9747 : block 9747 = true := by decide +kernel
private theorem block_9748 : block 9748 = true := by decide +kernel
private theorem block_9749 : block 9749 = true := by decide +kernel
private theorem block_9750 : block 9750 = true := by decide +kernel
private theorem block_9751 : block 9751 = true := by decide +kernel
private theorem block_9752 : block 9752 = true := by decide +kernel
private theorem block_9753 : block 9753 = true := by decide +kernel
private theorem block_9754 : block 9754 = true := by decide +kernel
private theorem block_9755 : block 9755 = true := by decide +kernel
private theorem block_9756 : block 9756 = true := by decide +kernel
private theorem block_9757 : block 9757 = true := by decide +kernel

theorem checked_S696 (b : ℕ) (hl : 9744 ≤ b) (hh : b < 9758) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9744 ∨ b = 9745 ∨ b = 9746 ∨ b = 9747 ∨ b = 9748 ∨ b = 9749 ∨ b = 9750 ∨ b = 9751 ∨ b = 9752 ∨ b = 9753 ∨ b = 9754 ∨ b = 9755 ∨ b = 9756 ∨ b = 9757 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9744
  · exact block_9745
  · exact block_9746
  · exact block_9747
  · exact block_9748
  · exact block_9749
  · exact block_9750
  · exact block_9751
  · exact block_9752
  · exact block_9753
  · exact block_9754
  · exact block_9755
  · exact block_9756
  · exact block_9757

end BFAsymptotic.ExactNode.CachedNode22
