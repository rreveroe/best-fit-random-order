import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9842 : block 9842 = true := by decide +kernel
private theorem block_9843 : block 9843 = true := by decide +kernel
private theorem block_9844 : block 9844 = true := by decide +kernel
private theorem block_9845 : block 9845 = true := by decide +kernel
private theorem block_9846 : block 9846 = true := by decide +kernel
private theorem block_9847 : block 9847 = true := by decide +kernel
private theorem block_9848 : block 9848 = true := by decide +kernel
private theorem block_9849 : block 9849 = true := by decide +kernel
private theorem block_9850 : block 9850 = true := by decide +kernel
private theorem block_9851 : block 9851 = true := by decide +kernel
private theorem block_9852 : block 9852 = true := by decide +kernel
private theorem block_9853 : block 9853 = true := by decide +kernel
private theorem block_9854 : block 9854 = true := by decide +kernel
private theorem block_9855 : block 9855 = true := by decide +kernel

theorem checked_S703 (b : ℕ) (hl : 9842 ≤ b) (hh : b < 9856) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9842 ∨ b = 9843 ∨ b = 9844 ∨ b = 9845 ∨ b = 9846 ∨ b = 9847 ∨ b = 9848 ∨ b = 9849 ∨ b = 9850 ∨ b = 9851 ∨ b = 9852 ∨ b = 9853 ∨ b = 9854 ∨ b = 9855 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9842
  · exact block_9843
  · exact block_9844
  · exact block_9845
  · exact block_9846
  · exact block_9847
  · exact block_9848
  · exact block_9849
  · exact block_9850
  · exact block_9851
  · exact block_9852
  · exact block_9853
  · exact block_9854
  · exact block_9855

end BFAsymptotic.ExactNode.CachedNode22
