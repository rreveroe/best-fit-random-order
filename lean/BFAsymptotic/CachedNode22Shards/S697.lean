import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9758 : block 9758 = true := by decide +kernel
private theorem block_9759 : block 9759 = true := by decide +kernel
private theorem block_9760 : block 9760 = true := by decide +kernel
private theorem block_9761 : block 9761 = true := by decide +kernel
private theorem block_9762 : block 9762 = true := by decide +kernel
private theorem block_9763 : block 9763 = true := by decide +kernel
private theorem block_9764 : block 9764 = true := by decide +kernel
private theorem block_9765 : block 9765 = true := by decide +kernel
private theorem block_9766 : block 9766 = true := by decide +kernel
private theorem block_9767 : block 9767 = true := by decide +kernel
private theorem block_9768 : block 9768 = true := by decide +kernel
private theorem block_9769 : block 9769 = true := by decide +kernel
private theorem block_9770 : block 9770 = true := by decide +kernel
private theorem block_9771 : block 9771 = true := by decide +kernel

theorem checked_S697 (b : ℕ) (hl : 9758 ≤ b) (hh : b < 9772) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9758 ∨ b = 9759 ∨ b = 9760 ∨ b = 9761 ∨ b = 9762 ∨ b = 9763 ∨ b = 9764 ∨ b = 9765 ∨ b = 9766 ∨ b = 9767 ∨ b = 9768 ∨ b = 9769 ∨ b = 9770 ∨ b = 9771 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9758
  · exact block_9759
  · exact block_9760
  · exact block_9761
  · exact block_9762
  · exact block_9763
  · exact block_9764
  · exact block_9765
  · exact block_9766
  · exact block_9767
  · exact block_9768
  · exact block_9769
  · exact block_9770
  · exact block_9771

end BFAsymptotic.ExactNode.CachedNode22
