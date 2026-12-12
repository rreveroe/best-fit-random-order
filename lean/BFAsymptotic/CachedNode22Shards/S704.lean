import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9856 : block 9856 = true := by decide +kernel
private theorem block_9857 : block 9857 = true := by decide +kernel
private theorem block_9858 : block 9858 = true := by decide +kernel
private theorem block_9859 : block 9859 = true := by decide +kernel
private theorem block_9860 : block 9860 = true := by decide +kernel
private theorem block_9861 : block 9861 = true := by decide +kernel
private theorem block_9862 : block 9862 = true := by decide +kernel
private theorem block_9863 : block 9863 = true := by decide +kernel
private theorem block_9864 : block 9864 = true := by decide +kernel
private theorem block_9865 : block 9865 = true := by decide +kernel
private theorem block_9866 : block 9866 = true := by decide +kernel
private theorem block_9867 : block 9867 = true := by decide +kernel
private theorem block_9868 : block 9868 = true := by decide +kernel
private theorem block_9869 : block 9869 = true := by decide +kernel

theorem checked_S704 (b : ℕ) (hl : 9856 ≤ b) (hh : b < 9870) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9856 ∨ b = 9857 ∨ b = 9858 ∨ b = 9859 ∨ b = 9860 ∨ b = 9861 ∨ b = 9862 ∨ b = 9863 ∨ b = 9864 ∨ b = 9865 ∨ b = 9866 ∨ b = 9867 ∨ b = 9868 ∨ b = 9869 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9856
  · exact block_9857
  · exact block_9858
  · exact block_9859
  · exact block_9860
  · exact block_9861
  · exact block_9862
  · exact block_9863
  · exact block_9864
  · exact block_9865
  · exact block_9866
  · exact block_9867
  · exact block_9868
  · exact block_9869

end BFAsymptotic.ExactNode.CachedNode22
