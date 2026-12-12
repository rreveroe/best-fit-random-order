import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_784 : block 784 = true := by decide +kernel
private theorem block_785 : block 785 = true := by decide +kernel
private theorem block_786 : block 786 = true := by decide +kernel
private theorem block_787 : block 787 = true := by decide +kernel
private theorem block_788 : block 788 = true := by decide +kernel
private theorem block_789 : block 789 = true := by decide +kernel
private theorem block_790 : block 790 = true := by decide +kernel
private theorem block_791 : block 791 = true := by decide +kernel
private theorem block_792 : block 792 = true := by decide +kernel
private theorem block_793 : block 793 = true := by decide +kernel
private theorem block_794 : block 794 = true := by decide +kernel
private theorem block_795 : block 795 = true := by decide +kernel
private theorem block_796 : block 796 = true := by decide +kernel
private theorem block_797 : block 797 = true := by decide +kernel

theorem checked_S056 (b : ℕ) (hl : 784 ≤ b) (hh : b < 798) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 784 ∨ b = 785 ∨ b = 786 ∨ b = 787 ∨ b = 788 ∨ b = 789 ∨ b = 790 ∨ b = 791 ∨ b = 792 ∨ b = 793 ∨ b = 794 ∨ b = 795 ∨ b = 796 ∨ b = 797 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_784
  · exact block_785
  · exact block_786
  · exact block_787
  · exact block_788
  · exact block_789
  · exact block_790
  · exact block_791
  · exact block_792
  · exact block_793
  · exact block_794
  · exact block_795
  · exact block_796
  · exact block_797

end BFAsymptotic.ExactNode.CachedNode22
