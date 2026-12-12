import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9786 : block 9786 = true := by decide +kernel
private theorem block_9787 : block 9787 = true := by decide +kernel
private theorem block_9788 : block 9788 = true := by decide +kernel
private theorem block_9789 : block 9789 = true := by decide +kernel
private theorem block_9790 : block 9790 = true := by decide +kernel
private theorem block_9791 : block 9791 = true := by decide +kernel
private theorem block_9792 : block 9792 = true := by decide +kernel
private theorem block_9793 : block 9793 = true := by decide +kernel
private theorem block_9794 : block 9794 = true := by decide +kernel
private theorem block_9795 : block 9795 = true := by decide +kernel
private theorem block_9796 : block 9796 = true := by decide +kernel
private theorem block_9797 : block 9797 = true := by decide +kernel
private theorem block_9798 : block 9798 = true := by decide +kernel
private theorem block_9799 : block 9799 = true := by decide +kernel

theorem checked_S699 (b : ℕ) (hl : 9786 ≤ b) (hh : b < 9800) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9786 ∨ b = 9787 ∨ b = 9788 ∨ b = 9789 ∨ b = 9790 ∨ b = 9791 ∨ b = 9792 ∨ b = 9793 ∨ b = 9794 ∨ b = 9795 ∨ b = 9796 ∨ b = 9797 ∨ b = 9798 ∨ b = 9799 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9786
  · exact block_9787
  · exact block_9788
  · exact block_9789
  · exact block_9790
  · exact block_9791
  · exact block_9792
  · exact block_9793
  · exact block_9794
  · exact block_9795
  · exact block_9796
  · exact block_9797
  · exact block_9798
  · exact block_9799

end BFAsymptotic.ExactNode.CachedNode22
